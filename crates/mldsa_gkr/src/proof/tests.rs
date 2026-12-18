use super::*;

fn report(case: &str, expected: &str, result: Result<(), Error>) {
    let observed = if result.is_ok() { "accept" } else { "reject" };
    assert_eq!(observed, expected, "{case}: {result:?}");
}

#[test]
fn native_entries_reject_an_empty_batch_before_processing_inputs() {
    assert_eq!(prove(&[], 0), Err(Error::BatchSize(0)));
    assert_eq!(verify(&[], &[0xff], 0), Err(Error::BatchSize(0)));
}

#[test]
fn a_valid_batch_count_can_exceed_the_memory_budget() {
    assert_eq!(
        prove(&[*crate::PADDING_RECORD], 0),
        Err(Error::Resource("insufficient memory for the prover working set")),
    );
    assert_eq!(
        verify(&[crate::padding()], &[0xff], 0),
        Err(Error::Resource("insufficient memory for the verifier working set")),
    );
}

#[test]
fn padding_proof_and_malformed_inputs() {
    let rows = [*crate::PADDING_RECORD; 16];
    let proof = prove(&rows, usize::MAX).unwrap();
    let records = [crate::padding(); 16];
    assert_eq!(
        read_for_leaf(&records, &proof).unwrap(),
        read(&records, &proof).unwrap()
    );
    negative_cases(&rows, &records, &proof);
}

fn negative_cases(rows: &[[u8; crate::SIGNED_RECORD_BYTES]], records: &[Record<'_>], proof: &[u8]) {
    let shape = crate::schedule::preflight(records.len()).unwrap();
    let trace = read(records, proof).unwrap();
    // The two scalar observations of a digest occupy only 32 bytes on the wire.
    let stream_bytes = trace.scalars.len() * 24 - shape.levels.len() * 16;
    let tail_rounds = shape.levels.last().unwrap().columns;
    let last_nonce = stream_bytes - (1 + 2 * tail_rounds) * 24;
    for (name, index, expected_reason) in [
        ("shape count", 0, "shape"),
        ("header depth", 24, "shape"),
        ("nonce encoding", last_nonce + 16, "GrindingNonce"),
        ("pruned opening sibling", proof.len() - 1, "MerkleRootMismatch"),
    ] {
        let mut altered = proof.to_vec();
        altered[index] ^= 1;
        let result = verify(records, &altered, usize::MAX);
        assert!(
            matches!(&result, Err(Error::Proof(reason)) if reason.contains(expected_reason)),
            "{result:?}"
        );
        report(name, "reject", result);
    }
    let truncated = verify(records, &proof[..16], usize::MAX);
    assert!(matches!(&truncated, Err(Error::Proof(reason)) if reason.contains("ProofExhausted")));
    report("truncated scalar header", "reject", truncated);
    // Put the extra byte between the two cursors so the rest is parsed as before.
    let mut extra = proof.to_vec();
    extra.insert(stream_bytes, 0);
    let trailing = verify(records, &extra, usize::MAX);
    assert!(matches!(&trailing, Err(Error::Proof(reason)) if reason.contains("ProofNotConsumed")));
    report("extra proof data", "reject", trailing);

    let mut invalid = rows.to_vec();
    invalid[0][crate::PUBLIC_KEY_BYTES] ^= 1;
    let result = prove(&invalid, usize::MAX).map(drop);
    assert_eq!(result, Err(Error::Record("challenge digest")));
    report("signature with changed message", "reject", result);

    let mut invalid_statement = records.to_vec();
    invalid_statement[0].context = b"nonempty";
    let result = verify(&invalid_statement, proof, usize::MAX);
    assert_eq!(result, Err(Error::Record("statement domain")));
    report("nonempty context", "reject", result);
}
