use aggregation::{MLDSA_LEAF_RECORDS, MldsaBatch};
use ml_dsa::{Keypair, MlDsa44, SigningKey};
use rand::{Rng, SeedableRng, rngs::StdRng};

pub(crate) fn check_count(count: usize) {
    assert!(
        count == 0 || count == MLDSA_LEAF_RECORDS,
        "this build uses {MLDSA_LEAF_RECORDS} ML-DSA-44 signatures per leaf"
    );
}

pub(crate) const SIGNER_SEED: u64 = 0;

fn signed_record(index: usize) -> [u8; mldsa_gkr::SIGNED_RECORD_BYTES] {
    let mut rng = StdRng::seed_from_u64(SIGNER_SEED + index as u64);
    let seed: [u8; 32] = rng.random();
    let key = SigningKey::<MlDsa44>::from_seed(&seed.into());
    let message: [u8; 32] = rng.random();
    let signature = key
        .expanded_key()
        .sign_deterministic(&message, &[])
        .expect("ML-DSA-44 signs");
    [
        key.verifying_key().encode().as_slice(),
        &message,
        signature.encode().as_slice(),
    ]
    .concat()
    .try_into()
    .unwrap()
}

pub(crate) struct Inputs {
    signed: Vec<[u8; mldsa_gkr::SIGNED_RECORD_BYTES]>,
    records: Vec<[u8; mldsa_gkr::RECORD_BYTES]>,
}

impl Inputs {
    pub(crate) fn new(leaf: usize, count: usize) -> Option<Self> {
        (count > 0).then(|| {
            let signed: Vec<_> = (leaf * count..(leaf + 1) * count).map(signed_record).collect();
            let records = signed.iter().map(|row| *row.first_chunk().unwrap()).collect();
            Self { signed, records }
        })
    }

    pub(crate) fn prove(&self) -> Vec<u8> {
        let _span = tracing::info_span!("inner proof").entered();
        mldsa_gkr::prove(&self.signed, usize::MAX).expect("ML-DSA-44 inner proof")
    }

    pub(crate) fn batch<'a>(&'a self, proof: &'a [u8]) -> MldsaBatch<'a> {
        MldsaBatch {
            records: &self.records,
            proof,
        }
    }
}

#[cfg(test)]
use mldsa_test_fixtures as fixtures;

#[test]
fn benchmark_signatures_follow_the_fixture_format() {
    use ml_dsa::{EncodedVerifyingKey, Signature, VerifyingKey};

    let first = signed_record(0);
    let second = signed_record(1);
    assert_eq!(first, signed_record(0));
    assert_ne!(
        first[..mldsa_gkr::PUBLIC_KEY_BYTES],
        second[..mldsa_gkr::PUBLIC_KEY_BYTES]
    );
    assert_ne!(
        first[mldsa_gkr::PUBLIC_KEY_BYTES..mldsa_gkr::SIGNATURE_OFFSET],
        second[mldsa_gkr::PUBLIC_KEY_BYTES..mldsa_gkr::SIGNATURE_OFFSET]
    );
    let mut rows = fixtures::accepted();
    rows.extend([first, second]);
    for (row, record) in rows.iter().zip(fixtures::public(&rows)) {
        let key = VerifyingKey::<MlDsa44>::decode(&EncodedVerifyingKey::<MlDsa44>::try_from(record.pk).unwrap());
        let signature = Signature::try_from(&row[mldsa_gkr::SIGNATURE_OFFSET..]).unwrap();
        let valid = key.verify_with_context(record.message, record.context, &signature);
        assert!(valid, "benchmark signature failed verification");
    }
}
