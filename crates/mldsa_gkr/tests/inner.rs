use mldsa_gkr::{Error, PADDING_RECORD, prove, schedule, statement, verify};
use mldsa_test_fixtures::{accepted, assert_verdict, fixtures, public};

fn checked(name: &str, expected: &str, result: Result<(), Error>, entry: &str) {
    let observed = if result.is_ok() { "accept" } else { "reject" };
    let reason = result.err().map_or_else(|| "checked proof".into(), |e| e.to_string());
    assert_verdict(name, expected, observed, &reason, entry);
}

#[test]
fn checked_inner_regression() {
    let mut rows = accepted();
    rows.push(*PADDING_RECORD);
    let records = public(&rows);
    let proof = prove(&rows, usize::MAX).unwrap();
    checked(
        "boundary-batch",
        "accept",
        verify(&records, &proof, usize::MAX),
        "mldsa_gkr::prove+verify",
    );
    checked(
        "fixed-padding",
        "accept",
        prove(&[*PADDING_RECORD], usize::MAX).and_then(|p| verify(&[mldsa_gkr::padding()], &p, usize::MAX)),
        "mldsa_gkr::prove+verify",
    );
    for fixture in fixtures().into_iter().filter(|f| {
        f.expected == "reject"
            && f.pk.len() == mldsa_gkr::PUBLIC_KEY_BYTES
            && f.signature.len() == mldsa_gkr::SIGNATURE_BYTES
    }) {
        let row = [fixture.pk, fixture.message, fixture.signature]
            .concat()
            .try_into()
            .unwrap();
        checked(
            fixture.name,
            "reject",
            prove(&[row], usize::MAX).map(drop),
            "mldsa_gkr::prove",
        );
    }
    let shape = schedule::preflight(records.len()).unwrap();
    let trace = mldsa_gkr::read(&records, &proof).unwrap();
    // The two scalar observations of a digest occupy only 32 bytes on the wire.
    let stream_bytes = trace.scalars.len() * 24 - shape.levels.len() * 16;
    let tail_rounds = shape.levels.last().unwrap().columns;
    let last_nonce = stream_bytes - (1 + 2 * tail_rounds) * 24;
    for (name, index) in [
        ("shape-count", 0),
        ("shape-depth", 24),
        ("nonce-encoding", last_nonce + 16),
        ("opening-sibling", proof.len() - 1),
    ] {
        let mut changed = proof.clone();
        changed[index] ^= 1;
        checked(
            name,
            "reject",
            verify(&records, &changed, usize::MAX),
            "mldsa_gkr::verify",
        );
    }
    checked(
        "truncated-inner",
        "reject",
        verify(&records, &proof[..16], usize::MAX),
        "mldsa_gkr::verify",
    );
    let mut changed = records.clone();
    changed[0].message = &[0; 32];
    checked(
        "inner-statement",
        "reject",
        verify(&changed, &proof, usize::MAX),
        "mldsa_gkr::verify",
    );
    changed = records.clone();
    changed[0].context = b"context";
    checked(
        "statement-context",
        "reject",
        verify(&changed, &proof, usize::MAX),
        "mldsa_gkr::verify",
    );
    let mut padded = rows.clone();
    padded.resize(17, *PADDING_RECORD);
    let proof = prove(&padded, usize::MAX).unwrap();
    checked(
        "padding-to-32",
        "accept",
        verify(&public(&padded), &proof, usize::MAX),
        "mldsa_gkr::prove+verify",
    );
    let mut reordered = padded.clone();
    reordered.swap(0, 1);
    assert_ne!(statement(&public(&padded)), statement(&public(&reordered)));
    checked(
        "ordered-position-tags",
        "reject",
        verify(&public(&reordered), &proof, usize::MAX),
        "mldsa_gkr::verify",
    );
    padded.push(*PADDING_RECORD);
    checked(
        "real-padding-tag",
        "reject",
        verify(&public(&padded), &proof, usize::MAX),
        "mldsa_gkr::verify",
    );
    for (n, depth) in [(4097, 13), (1 << 24, 24)] {
        let shape = schedule::preflight(n).unwrap();
        assert_eq!((shape.depth, shape.padded), (depth, 1 << depth));
        assert_verdict(
            &format!("tag-guard-{n}"),
            "accept",
            "accept",
            "schedule only; no proof allocation",
            "schedule::preflight",
        );
        let refusal = shape.check_prover_memory(0).unwrap_err();
        assert!(matches!(refusal, Error::Resource(_)));
        assert_verdict(
            &format!("memory-guard-{n}"),
            "reject",
            "reject",
            &refusal.to_string(),
            "Preflight::check_prover_memory",
        );
    }
    assert_eq!(schedule::preflight((1 << 24) + 1), Err(Error::BatchSize((1 << 24) + 1)));
    assert_verdict(
        "tag-guard-16777217",
        "reject",
        "reject",
        "outside the position tag domain",
        "schedule::preflight",
    );
}
