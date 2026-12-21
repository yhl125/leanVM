use aggregation::*;
use dispatch::TieredProver;
fn check(name: &str, expected: bool, observed: bool, reason: &str, entry: &str) {
    let verdict = |v| if v { "accept" } else { "reject" };
    mldsa_test_fixtures::assert_verdict(name, verdict(expected), verdict(observed), reason, entry);
}

fn init() {
    TieredProver::set_num_threads(std::thread::available_parallelism().unwrap().get().min(8));
    TieredProver::init();
}

#[test]
fn checked_aggregation_regression() {
    init();
    assert_eq!(PROTOCOL_VERSION, 11);
    let claims = AggregateClaims {
        mldsa: vec![([1; 32], [2; 32])],
        ..Default::default()
    };
    let encoded = claims.to_bytes();
    assert_eq!(AggregateClaims::from_bytes(&encoded), Some(claims));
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
}
