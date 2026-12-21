//! Compatibility and public common-image integration checks.
use aggregation::{
    AggregateError, CommonBatch, CommonProof, PROTOCOL_VERSION, aggregate_common, common_guest, multiset::*,
};
use dispatch::TieredProver;

const IDS: [usize; 3] = [44, 65, 87];
const RAM: usize = 12 << 30;
type Node = (LocalClaims, CommonProof);

fn hex(d: Word) -> String {
    d.map(|b| format!("{b:02x}")).concat()
}
fn row(name: &str, expected: bool, observed: bool, reason: &str) {
    let verdict = |v| if v { "accept" } else { "reject" };
    mldsa_test_fixtures::assert_verdict(name, verdict(expected), verdict(observed), reason, "common");
}

#[derive(Clone)]
struct Batch {
    set: Set,
    records: Vec<Vec<u8>>,
    proof: Vec<u8>,
}
impl Batch {
    fn load(i: usize, n: usize) -> Self {
        let set = SETS[i];
        let decode = |hex: &str| {
            assert!(hex.len().is_multiple_of(2));
            (0..hex.len())
                .step_by(2)
                .map(|j| u8::from_str_radix(&hex[j..j + 2], 16).unwrap())
                .collect::<Vec<_>>()
        };
        let (rows, proof) = if i == 0 {
            let rows: Vec<[u8; 3764]> = include_str!("support/direct44.hex")
                .lines()
                .take(n)
                .map(|line| decode(line).try_into().unwrap())
                .collect();
            let proof = mldsa_gkr::prove(&rows, RAM).unwrap();
            (rows.iter().map(|r| r.to_vec()).collect::<Vec<_>>(), proof)
        } else {
            use mldsa_gkr::{entry, sets::Set as Inner};
            let (inner, data) = if i == 1 {
                (
                    Inner::Dsa65,
                    include_str!("../../mldsa_gkr/tests/fixtures/sets/65/records.tsv"),
                )
            } else {
                (
                    Inner::Dsa87,
                    include_str!("../../mldsa_gkr/tests/fixtures/sets/87/records.tsv"),
                )
            };
            let rows: Vec<_> = data
                .lines()
                .take(2)
                .map(|line| {
                    let fields: Vec<_> = line.split('\t').collect();
                    assert_eq!(fields[1], "accept");
                    decode(&fields[3..].concat())
                })
                .cycle()
                .take(n)
                .collect();
            let signed: Vec<_> = rows.iter().map(|r| entry::Signed::parse(inner, r).unwrap()).collect();
            let proof = entry::prove(&signed, RAM).unwrap();
            (rows, proof)
        };
        assert_eq!(rows.len(), n);
        let records = rows.iter().map(|r| set.record(r).unwrap().to_vec()).collect();
        Self { set, records, proof }
    }
    fn deps(&self) -> Vec<Triple> {
        let width = self.set.sizes().0;
        self.records
            .iter()
            .map(|r| {
                self.set
                    .dependency(&r[..width], r[width..width + 32].try_into().unwrap())
                    .unwrap()
            })
            .collect()
    }
}
fn prove(children: &[Node], batch: Option<&Batch>, declare: Option<&LocalClaims>) -> Result<Node, AggregateError> {
    let records: Vec<_> = batch
        .into_iter()
        .flat_map(|b| b.records.iter().map(Vec::as_slice))
        .collect();
    let direct = batch.map(|b| CommonBatch {
        set: b.set,
        records: &records,
        proof: &b.proof,
        available_bytes: RAM,
    });
    aggregate_common(children, vec![], vec![], direct, None, declare, 1).map(|(c, p, _)| (c, p))
}
fn accepted(name: &str, children: &[Node], batch: Option<&Batch>) -> Node {
    let mut deps: Vec<_> = children
        .iter()
        .flat_map(|(c, _)| c.local_dependencies().unwrap())
        .collect();
    if let Some(b) = batch {
        deps.extend(b.deps());
    }
    deps.sort_unstable();
    deps.dedup();
    let (c, p) = prove(children, batch, None).unwrap();
    assert_eq!(c.local_dependencies().unwrap(), deps);
    row(
        &format!("parse-claims-{name}"),
        true,
        LocalClaims::decode(&c.encode().unwrap()).unwrap() == c,
        "strict claim frame round trip",
    );
    let q = round_trip(name, &p);
    let wire = q.to_bytes();
    edges(name, children);
    println!(
        "node\t{name}\t{}\t{}\t{}\t{:?}",
        wire.len(),
        hex(keccak256::hash(&wire)),
        hex(keccak256::hash(&c.encode().unwrap())),
        c.lanes().map(|l| l.len())
    );
    row(name, true, q.verify(&c), "proved, exact union, decoded and verified");
    (c, q)
}

fn edges(name: &str, children: &[Node]) {
    for (i, (claims, proof)) in children.iter().enumerate() {
        row(
            &format!("edge-{name}-{i}"),
            true,
            proof.verify(claims),
            "verified child at this index and built parent",
        );
    }
}

fn round_trip(name: &str, proof: &CommonProof) -> CommonProof {
    let wire = proof.to_bytes();
    let decoded = CommonProof::from_bytes(&wire, PROTOCOL_VERSION).unwrap();
    row(
        &format!("parse-{name}"),
        true,
        decoded.to_bytes() == wire,
        "common envelope round trip",
    );
    decoded
}

fn copy_node((c, p): &Node) -> Node {
    (LocalClaims::decode(&c.encode().unwrap()).unwrap(), p.clone())
}
fn rejected(name: &str, outcome: Result<Node, AggregateError>, expected: AggregateError) {
    let error = outcome.unwrap_err();
    assert_eq!(error, expected);
    row(name, false, false, &error.to_string());
}

fn wrong_modes(leaf: &Node) {
    let wire = leaf.1.to_bytes();
    row(
        "version",
        false,
        CommonProof::from_bytes(&wire, 10).is_some(),
        "unsupported external protocol version",
    );
    row(
        "short-envelope",
        false,
        CommonProof::from_bytes(&wire[..623], 11).is_some(),
        "deferred prefix needs 624 bytes",
    );
    for index in 0..=25 {
        let mut changed = wire.clone();
        changed[index * 24 + 16] ^= 1;
        let p = CommonProof::from_bytes(&changed, 11).unwrap();
        row(
            &format!("parse-deferred-{index}"),
            true,
            p.to_bytes() == changed,
            "prefix split only",
        );
        row(
            &format!("deferred-{index}"),
            false,
            p.verify(&leaf.0),
            "changed deferred scalar in common statement",
        );
        let (c, _) = copy_node(leaf);
        rejected(
            &format!("edge-deferred-{index}"),
            prove(&[(c, p)], None, None),
            AggregateError::InvalidChild,
        );
    }
    for (name, mut bytes) in [
        ("child-shape", wire.clone()),
        ("outer-trailing", wire.clone()),
        ("outer-short", wire),
    ] {
        match name {
            "child-shape" => bytes[624..632].fill(0xff),
            "outer-trailing" => bytes.push(0),
            _ => {
                bytes.pop();
            }
        }
        let p = CommonProof::from_bytes(&bytes, 11).unwrap();
        row(
            &format!("parse-{name}"),
            true,
            p.to_bytes() == bytes,
            "prefix split only",
        );
        row(
            name,
            false,
            p.verify(&leaf.0),
            "common VM proof shape or exact consumption",
        );
        let (c, _) = copy_node(leaf);
        rejected(
            &format!("edge-{name}"),
            prove(&[(c, p)], None, None),
            AggregateError::InvalidChild,
        );
    }
}

fn lanes(leaves: &[Node], direct: &[Batch]) {
    let (w, m, h) = direct[0].deps()[0];
    let equal = local_from_dependencies(&[(SETS[1].word(), m, h), (w, m, h), (w, m, h)]).unwrap();
    assert_eq!(equal.legacy.mldsa, equal.dsa65);
    assert_ne!(equal.commitments().unwrap()[0], equal.commitments().unwrap()[1]);
    row(
        "equal-pair-two-tags",
        true,
        equal.local_dependencies().unwrap().len() == 2,
        "two distinct commitments and two canonical triples",
    );
    let mut changed = copy_node(&leaves[1]);
    changed.0.dsa65[0] = (h, m);
    row(
        "wrong-lane-pair",
        false,
        changed.1.verify(&changed.0),
        "44 pair substituted in 65 lane",
    );
    rejected(
        "wrong-lane-child",
        prove(&[changed], None, None),
        AggregateError::InvalidChild,
    );
    let mut extra = copy_node(&leaves[0]);
    extra.0.dsa65.push((h, m));
    row(
        "verify-extra-lane",
        false,
        extra.1.verify(&extra.0),
        "undeclared lane added",
    );
    rejected("extra-lane", prove(&[extra], None, None), AggregateError::InvalidChild);
    let mut duplicate = copy_node(&leaves[2]);
    duplicate.0.dsa87.push(duplicate.0.dsa87[0]);
    row(
        "verify-duplicate-child-slot",
        false,
        duplicate.1.verify(&duplicate.0),
        "child list must strictly increase",
    );
    rejected(
        "duplicate-child-slot",
        prove(&[duplicate], None, None),
        AggregateError::InvalidChild,
    );
    let frame = equal.encode().unwrap();
    let mut reversed = frame.clone();
    reversed[8..].rotate_left(96);
    let mut repeated = frame.clone();
    repeated.copy_within(8..104, 104);
    let mut long = frame.clone();
    long.push(0);
    for (name, bytes, why) in [
        ("frame-short", &frame[..199], Error::Length),
        ("frame-long", &long, Error::TrailingBytes),
        ("frame-order", &reversed, Error::Unsorted),
        ("frame-repeated", &repeated, Error::Duplicate),
    ] {
        let result = LocalClaims::decode(bytes);
        row(name, false, result.is_ok(), &format!("{why:?}"));
        assert_eq!(result.unwrap_err(), why);
    }
    let mut nonzero = w;
    nonzero[0] = 1;
    let mut unknown = w;
    unknown[31] = 0x15;
    for (case, word, why) in [
        ("scheme-prefix", nonzero, Error::SchemePrefix),
        ("unknown-id", unknown, Error::UnknownTag),
    ] {
        let error = local_from_dependencies(&[(word, m, h)]).unwrap_err();
        assert_eq!(error, why);
        row(case, false, false, &format!("{error:?}"));
    }
    let mut mixed = direct[0].clone();
    mixed.records.push(direct[1].records[0].clone());
    rejected(
        "mixed-direct",
        prove(&[], Some(&mixed), None),
        AggregateError::InvalidInput("record width for selected ML-DSA set"),
    );
    let mixed = accepted("children-44-65", &leaves[..2], None);
    let other = accepted("children-65-87", &leaves[1..], None);
    rejected(
        "missing-child",
        prove(&leaves[..1], None, Some(&mixed.0)),
        AggregateError::InvalidInput("a requested claim is not covered by the inputs"),
    );
    let root = accepted("mixed-no-direct", &[mixed, other], None);
    assert_eq!(root.0.lanes().map(|l| l.len()), [1; 3]);
    let children = [root];
    let (c, p) = prove(&children, None, Some(&leaves[1].0)).unwrap();
    edges("only-65", &children);
    let p = round_trip("only-65", &p);
    row(
        "only-65",
        true,
        c == leaves[1].0 && p.verify(&c),
        "inherited omissions occupy extra slots",
    );
}

#[test]
fn common_matrix() {
    TieredProver::set_num_threads(4);
    TieredProver::init();
    let g = common_guest();
    println!(
        "image\tcommon\t{PROTOCOL_VERSION}\t{}\t{}\t{}\t{}",
        g.code_len(),
        g.prog.len(),
        g.stacked_bytecode().len().ilog2(),
        hex(g.bytecode().fiat_shamir_iv())
    );
    assert_eq!(PROTOCOL_VERSION, 11);
    let mut leaves = Vec::new();
    let direct = [0, 1, 2].map(|i| Batch::load(i, 1));
    for (i, (&set, id)) in SETS.iter().zip(IDS).enumerate() {
        let mut batch = direct[i].clone();
        for (name, delta) in [("short", -1), ("long", 1)] {
            let width = direct[i].records[0].len().checked_add_signed(delta).unwrap();
            batch.records[0].resize(width, 0);
            rejected(
                &format!("record-{id}-{name}"),
                prove(&[], Some(&batch), None),
                AggregateError::InvalidInput("record width for selected ML-DSA set"),
            );
        }
        for k in [64, 72] {
            let (_, m, h) = direct[i].deps()[0];
            let mut slot = encode_slots(&[(h, m)]).unwrap();
            slot[k] = 1;
            let result = decode_slots(&slot, 1);
            row(&format!("slot-{id}-{k}"), false, result.is_ok(), "nonzero padding limb");
            assert_eq!(result.unwrap_err(), Error::Padding);
        }
        let cap = 1usize << (24 - i);
        row(
            &format!("cap-{id}"),
            true,
            set.preflight(cap) == Ok(24 - i),
            "preflight only at maximum",
        );
        for n in [0, cap + 1] {
            let err = set.preflight(n).unwrap_err();
            row(&format!("count-{id}-{n}"), false, false, &err.to_string());
        }
        if i == 2 {
            let err = set.preflight(1 << 23).unwrap_err();
            row("87-depth-23", false, false, &err.to_string());
        }
        let mut b = Batch {
            set,
            records: vec![],
            proof: vec![],
        };
        rejected(
            &format!("empty-{id}"),
            prove(&[], Some(&b), None),
            AggregateError::InvalidInput("ML-DSA count outside the selected profile"),
        );
        for n in [1, 2, 16, 17] {
            b = if n == 1 { direct[i].clone() } else { Batch::load(i, n) };
            let node = accepted(&format!("direct-{id}-{n}"), &[], Some(&b));
            let depth = set.preflight(n).unwrap();
            let padded = if n == 17 { 32 } else { 16 };
            row(
                &format!("padding-{id}-{n}"),
                true,
                1usize << depth == padded && node.0.lanes()[i].len() == if i == 0 { n } else { n.min(2) },
                "only real distinct claims in the padded tree",
            );
            if n == 1 {
                leaves.push(node);
            }
        }
        b.proof.push(0);
        rejected(
            &format!("inner-trailing-{id}"),
            prove(&[], Some(&b), None),
            AggregateError::InvalidInput("ML-DSA proof transport"),
        );
    }
    for (i, child) in leaves.iter().enumerate() {
        for (j, b) in direct.iter().enumerate() {
            accepted(
                &format!("child-{}-direct-{}", IDS[i], IDS[j]),
                std::slice::from_ref(child),
                Some(b),
            );
        }
    }
    lanes(&leaves, &direct);
    wrong_modes(&leaves[0]);
    stock_and_da(&direct[2]);
}

fn stock_and_da(b: &Batch) {
    let message = [23; lean_xmss::MESSAGE_LEN];
    let key = lean_xmss::LeanXmssExpandedSecretKey::pruned(&[5; 32], 0..=0).unwrap();
    let xmss = (key.public_key(), message, lean_xmss::sign(&key, &message, 0));
    let seed = [9; lean_sphincs::SECRET_KEY_LEN];
    let sphincs = (
        lean_sphincs::key_gen(&seed),
        message,
        lean_sphincs::sign(&seed, &message),
    );
    let blobs = lean_da::BlobMatrix::build(&[[7; lean_da::BLOB_SYMBOLS]]).unwrap();
    let (c, p, _) = aggregate_common(&[], vec![xmss], vec![sphincs], None, Some(&blobs), None, 1).unwrap();
    assert!(c.lanes().iter().all(|l| l.is_empty()));
    assert_eq!(c.legacy.da_commitment, Some(blobs.commitment()));
    row(
        "empty-lanes",
        true,
        p.verify(&c),
        "both stock schemes and LeanDA with all three empty lane hashes",
    );
    let children = [(c, round_trip("empty-lanes", &p))];
    let (mut parent, q) = prove(&children, Some(b), None).unwrap();
    edges("stock-child", &children);
    let q = round_trip("stock-child", &q);
    assert_eq!(parent.legacy.da_commitment, Some(blobs.commitment()));
    row(
        "stock-child",
        true,
        q.verify(&parent),
        "inherited stock claims and LeanDA with a direct 87 batch",
    );
    assert_eq!(parent.local_dependencies(), Err(Error::Stock));
    row("stock-export", false, false, "stock claims prevent local projection");
    parent.legacy.lean_xmss.clear();
    parent.legacy.lean_sphincs.clear();
    assert_eq!(parent.local_dependencies(), Err(Error::Da));
    row("da-export", false, false, "a LeanDA root prevents local projection");
}
