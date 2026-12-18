use aggregation::*;
use dispatch::TieredProver;
use mldsa_test_fixtures::{accepted, public};

type Node = (AggregateClaims, AggregateProof);

fn check(name: &str, expected: bool, observed: bool, reason: &str, entry: &str) {
    let verdict = |v| if v { "accept" } else { "reject" };
    mldsa_test_fixtures::assert_verdict(name, verdict(expected), verdict(observed), reason, entry);
}

fn init() {
    TieredProver::set_num_threads(std::thread::available_parallelism().unwrap().get().min(8));
    TieredProver::init();
}

fn checked_node(name: &str, claims: AggregateClaims, proof: AggregateProof) -> Node {
    let wire = proof.to_bytes();
    let received = AggregateProof::from_mldsa_bytes(&wire).unwrap();
    assert_eq!(received.to_bytes(), wire);
    assert_eq!(AggregateClaims::from_bytes(&claims.to_bytes()), Some(claims.clone()));
    check(
        name,
        true,
        received.verify(&claims),
        "decoded proof envelope",
        "AggregateProof::from_mldsa_bytes+verify",
    );
    (claims, received)
}

fn leaf(name: &str, rows: &[[u8; 3764]], stock: bool) -> Node {
    let inner = mldsa_gkr::prove(rows, usize::MAX).unwrap();
    mldsa_gkr::verify(&public(rows), &inner, usize::MAX).unwrap();
    let records: Vec<[u8; 1376]> = rows.iter().map(|r| r[..1376].try_into().unwrap()).collect();
    let (xmss, sphincs) = if stock {
        let message = [17; lean_xmss::MESSAGE_LEN];
        let key = lean_xmss::LeanXmssExpandedSecretKey::pruned(&[41; 32], 0..=0).unwrap();
        let xs = (key.public_key(), message, lean_xmss::sign(&key, &message, 0));
        assert!(lean_xmss::verify(&xs.0, &xs.1, &xs.2));
        let secret = [77; lean_sphincs::SECRET_KEY_LEN];
        let ss = (
            lean_sphincs::key_gen(&secret),
            message,
            lean_sphincs::sign(&secret, &message),
        );
        assert!(lean_sphincs::verify(&ss.0, &ss.1, &ss.2));
        (vec![xs], vec![ss])
    } else {
        (vec![], vec![])
    };
    let (claims, proof, _) = aggregate_mldsa(
        &[],
        xmss,
        sphincs,
        Some(MldsaBatch {
            records: &records,
            proof: &inner,
        }),
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    )
    .unwrap();
    let mut expected: Vec<_> = records
        .iter()
        .map(|r| {
            (
                mldsa_key_hash(r[..1312].try_into().unwrap()),
                r[1312..1344].try_into().unwrap(),
            )
        })
        .collect();
    expected.sort_unstable();
    expected.dedup();
    assert_eq!(claims.mldsa, expected);
    assert_eq!(claims.lean_xmss.len(), usize::from(stock));
    assert_eq!(claims.lean_sphincs.len(), usize::from(stock));
    checked_node(name, claims, proof)
}

fn merge(name: &str, children: &[Node], output: OutputClaims<'_>) -> Node {
    let (claims, proof, _) = aggregate_mldsa(children, vec![], vec![], None, None, output, MIN_LOG_INV_RATE).unwrap();
    let mut union = AggregateClaims::default();
    for (claims, _) in children {
        union.lean_xmss.extend(&claims.lean_xmss);
        union.lean_sphincs.extend(&claims.lean_sphincs);
        union.mldsa.extend(&claims.mldsa);
    }
    union.lean_xmss.sort_unstable();
    union.lean_xmss.dedup();
    union.lean_sphincs.sort_unstable();
    union.lean_sphincs.dedup();
    union.mldsa.sort_unstable();
    union.mldsa.dedup();
    assert_eq!(
        &claims,
        match output {
            OutputClaims::All => &union,
            OutputClaims::Only(wanted) => wanted,
        }
    );
    checked_node(name, claims, proof)
}

fn refused(name: &str, children: &[Node], output: OutputClaims<'_>) {
    let result = aggregate_mldsa(children, vec![], vec![], None, None, output, MIN_LOG_INV_RATE);
    let reason = result.unwrap_err().to_string();
    check(name, false, false, &reason, "aggregate_mldsa");
}

#[test]
fn checked_aggregation_regression() {
    init();
    assert_eq!(PROTOCOL_VERSION, 11);
    let inputs = accepted();
    let rows: Vec<_> = (0..1024).map(|i| inputs[i % inputs.len()]).collect();
    let left = leaf("mldsa-leaf", &rows, false);
    let right = leaf("mixed-leaf", &rows, true);
    let mut mixed = right.0.clone();
    mixed.lean_xmss.clear();
    check(
        "mixed-sphincs-export",
        false,
        claims_to_eip_dependencies(&mixed).is_ok(),
        "40-byte SPHINCS pairs have no dependency encoding",
        "claims_to_eip_dependencies",
    );
    let children = [left.clone(), right];
    let parent = merge("honest-two-child", &children, OutputClaims::All);
    for scheme in ["xmss", "sphincs"] {
        let mut duplicate = children[1].0.clone();
        if scheme == "xmss" {
            duplicate.lean_xmss.push(duplicate.lean_xmss[0]);
        } else {
            duplicate.lean_sphincs.push(duplicate.lean_sphincs[0]);
        }
        refused(
            &format!("duplicate-{scheme}-request"),
            &children,
            OutputClaims::Only(&duplicate),
        );
        let mut unsorted = children[1].0.clone();
        if scheme == "xmss" {
            let mut extra = unsorted.lean_xmss[0];
            extra.1[0] ^= 1;
            unsorted.lean_xmss.push(extra);
            unsorted.lean_xmss.sort_unstable_by(|a, b| b.cmp(a));
        } else {
            let mut extra = unsorted.lean_sphincs[0];
            extra.1[0] ^= 1;
            unsorted.lean_sphincs.push(extra);
            unsorted.lean_sphincs.sort_unstable_by(|a, b| b.cmp(a));
        }
        refused(
            &format!("unsorted-{scheme}-request"),
            &children,
            OutputClaims::Only(&unsorted),
        );
    }
    let subset = AggregateClaims {
        mldsa: vec![left.0.mldsa[0]],
        ..Default::default()
    };
    merge("inherited-projection", &[parent], OutputClaims::Only(&subset));

    let mut wrong = left.0.clone();
    wrong.mldsa[0].1[0] ^= 1;
    wrong.mldsa.sort_unstable();
    check(
        "changed-public-statement",
        false,
        left.1.verify(&wrong),
        "public statement differs",
        "AggregateProof::verify",
    );
    let mut duplicate = left.0.clone();
    duplicate.mldsa.insert(0, duplicate.mldsa[0]);
    check(
        "duplicate-claims",
        false,
        left.1.verify(&duplicate),
        "claim list is not strictly sorted",
        "AggregateProof::verify",
    );
    refused("duplicate-request", &children, OutputClaims::Only(&duplicate));
    let mut unsorted = left.0.clone();
    unsorted.mldsa.swap(0, 1);
    check(
        "unsorted-claims",
        false,
        left.1.verify(&unsorted),
        "claim list is not strictly sorted",
        "AggregateProof::verify",
    );
    refused("unsorted-request", &children, OutputClaims::Only(&unsorted));
    refused("unsorted-child", &[(unsorted, left.1.clone())], OutputClaims::All);
    let uncovered = AggregateClaims {
        mldsa: vec![([255; 32], [255; 32])],
        ..Default::default()
    };
    refused("uncovered-claim", &children, OutputClaims::Only(&uncovered));

    let wire = left.1.to_bytes();
    let vars = mldsa_guest().stacked_bytecode().len().trailing_zeros() as usize;
    let mut deferred = wire.clone();
    deferred[vars * 16] ^= 1;
    let mut opening = wire.clone();
    *opening.last_mut().unwrap() ^= 1;
    let mut trailing = wire.clone();
    trailing.push(0);
    let mut version = 6u32.to_le_bytes().to_vec();
    version.extend(&wire);
    for (name, bytes) in [
        ("deferred-envelope", deferred),
        ("outer-opening", opening),
        ("outer-trailing", trailing),
        ("version-prefix", version),
        ("short-envelope", wire[..16].to_vec()),
    ] {
        check(
            name,
            false,
            AggregateProof::from_mldsa_bytes(&bytes).is_some_and(|p| p.verify(&left.0)),
            "target envelope or checked VM proof rejected",
            "AggregateProof::from_mldsa_bytes+verify",
        );
    }
    let mut malformed = wire.clone();
    malformed[(vars + 1) * 16] ^= 1;
    let child = AggregateProof::from_mldsa_bytes(&malformed).unwrap();
    check(
        "malformed-child-verification",
        false,
        child.verify(&left.0),
        "malformed VM shape",
        "AggregateProof::verify",
    );
    refused("malformed-child-merge", &[(left.0.clone(), child)], OutputClaims::All);
    refused("changed-child-statement", &[(wrong, left.1.clone())], OutputClaims::All);

    let encoded = left.0.to_bytes();
    let mut extra = encoded.clone();
    extra.push(0);
    let mut flag = encoded.clone();
    *flag.last_mut().unwrap() = 2;
    let mut count = encoded.clone();
    count[..8].copy_from_slice(&u64::MAX.to_le_bytes());
    for (name, bytes) in [
        ("claims-trailing", extra),
        ("claims-flag", flag),
        ("claims-count", count),
        ("claims-truncated", encoded[..encoded.len() - 1].to_vec()),
        ("empty-third-list", vec![0; 25]),
    ] {
        check(
            name,
            false,
            AggregateClaims::from_bytes(&bytes).is_some(),
            "noncanonical claim encoding",
            "AggregateClaims::from_bytes",
        );
    }
    let dependencies = claims_to_eip_dependencies(&left.0).unwrap();
    assert!(
        dependencies
            .iter()
            .all(|(scheme, _, _)| scheme[..31] == [0; 31] && scheme[31] == 0x12)
    );
    assert_eq!(claims_from_eip_dependencies(&dependencies).unwrap(), left.0);
    let mut repeated = dependencies.clone();
    repeated.reverse();
    repeated.extend(&dependencies);
    assert_eq!(claims_from_eip_dependencies(&repeated).unwrap(), left.0);
    check(
        "eip-claim-triple",
        true,
        true,
        "scheme 0x12, data hash, Keccak key hash",
        "claims_to_eip_dependencies+claims_from_eip_dependencies",
    );
    // Callers resolve the transaction's zero field before passing the data hash.
    let mut resolved = dependencies[0];
    resolved.1 = [0; 32];
    assert_eq!(
        claims_from_eip_dependencies(&[resolved]).unwrap().mldsa,
        [(resolved.2, resolved.1)]
    );
    let mut bad = dependencies.clone();
    bad[0].0[0] = 1;
    let reason = claims_from_eip_dependencies(&bad).unwrap_err().to_string();
    check(
        "dependency-scheme-word",
        false,
        false,
        &reason,
        "claims_from_eip_dependencies",
    );
    bad = dependencies.clone();
    for id in [0x10, 0x11] {
        bad[0].0[31] = id;
        check(
            &format!("unsupported-0x{id:x}"),
            false,
            false,
            &claims_from_eip_dependencies(&bad).unwrap_err().to_string(),
            "claims_from_eip_dependencies",
        );
    }
    bad[0].0[31] = 0x13;
    check(
        "unsupported-dependency-scheme",
        false,
        false,
        &claims_from_eip_dependencies(&bad).unwrap_err().to_string(),
        "claims_from_eip_dependencies",
    );

    let key = lean_xmss::LeanXmssExpandedSecretKey::pruned(&[43; 32], 0..=0).unwrap();
    let message = [19; lean_xmss::MESSAGE_LEN];
    let secret = [79; lean_sphincs::SECRET_KEY_LEN];
    let (stock_claims, stock_proof, _) = aggregate(
        &[],
        vec![(key.public_key(), message, lean_xmss::sign(&key, &message, 0))],
        vec![(
            lean_sphincs::key_gen(&secret),
            message,
            lean_sphincs::sign(&secret, &message),
        )],
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    )
    .unwrap();
    check(
        "stock-only",
        true,
        AggregateProof::from_bytes(&stock_proof.to_bytes())
            .unwrap()
            .verify(&stock_claims),
        "checked stock guest",
        "aggregate+AggregateProof::verify",
    );
    check(
        "stock-wrong-guest",
        false,
        AggregateProof::from_mldsa_bytes(&stock_proof.to_bytes()).is_some_and(|p| p.verify(&stock_claims)),
        "proof binds the selected guest IV",
        "AggregateProof::from_mldsa_bytes+verify",
    );
    let original = mldsa_gkr::prove(&rows, usize::MAX).unwrap();
    let bad_count = rows[..rows.len() - 1]
        .iter()
        .map(|r| r[..1376].try_into().unwrap())
        .collect::<Vec<_>>();
    let result = aggregate_mldsa(
        &[],
        vec![],
        vec![],
        Some(MldsaBatch {
            records: &bad_count,
            proof: &original,
        }),
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    );
    check(
        "leaf-count-guard",
        false,
        false,
        &result.unwrap_err().to_string(),
        "aggregate_mldsa",
    );
}
