use aggregation::{CommonBatch, multiset::Set};
use ml_dsa::{Keypair, MlDsa44, SigningKey};
use rand::{Rng, SeedableRng, rngs::StdRng};

pub(crate) fn check_count(count: usize) {
    if count > 0 {
        Set::Dsa44
            .preflight(count)
            .expect("ML-DSA count outside the selected profile");
    }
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
}

impl Inputs {
    pub(crate) fn new(leaf: usize, count: usize) -> Option<Self> {
        (count > 0).then(|| {
            let signed: Vec<_> = (leaf * count..(leaf + 1) * count).map(signed_record).collect();
            Self { signed }
        })
    }

    pub(crate) fn prove(&self) -> Vec<u8> {
        let _span = tracing::info_span!("inner proof").entered();
        mldsa_gkr::prove(&self.signed, usize::MAX).expect("ML-DSA-44 inner proof")
    }

    pub(crate) fn verify(&self, proof: &[u8]) {
        let records: Vec<_> = self.signed.iter().map(mldsa_gkr::Record::from).collect();
        mldsa_gkr::verify(&records, proof, usize::MAX).expect("inner proof verifies");
    }

    pub(crate) fn records(&self) -> Vec<&[u8]> {
        self.signed.iter().map(|row| Set::Dsa44.record(row).unwrap()).collect()
    }
}

pub(crate) fn batch<'a>(records: &'a [&'a [u8]], proof: &'a [u8]) -> CommonBatch<'a> {
    CommonBatch {
        set: Set::Dsa44,
        records,
        proof,
        available_bytes: usize::MAX,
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
