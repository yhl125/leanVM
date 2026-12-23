use aggregation::{
    CommonBatch,
    multiset::{LocalClaims, Set},
};
use ml_dsa::{Keypair, MlDsa44, MlDsa65, MlDsa87, MlDsaParams, SigningKey};
use mldsa_gkr::{entry, sets::Set as Native};
use rand::{Rng, SeedableRng, rngs::StdRng};

pub(crate) fn check_count(set: Set, count: usize) {
    if count > 0 {
        set.preflight(count).expect("ML-DSA count outside the selected profile");
    }
}

pub(crate) const SIGNER_SEED: u64 = 0;

fn signed_record<P: MlDsaParams>(index: usize) -> Vec<u8> {
    let mut rng = StdRng::seed_from_u64(SIGNER_SEED + index as u64);
    let seed: [u8; 32] = rng.random();
    let key = SigningKey::<P>::from_seed(&seed.into());
    let message: [u8; 32] = rng.random();
    let signature = key
        .expanded_key()
        .sign_deterministic(&message, &[])
        .expect("ML-DSA signs");
    [
        key.verifying_key().encode().as_slice(),
        &message,
        signature.encode().as_slice(),
    ]
    .concat()
}

pub(crate) fn parse_set(value: &str) -> Result<Set, &'static str> {
    match value {
        "44" => Ok(Set::Dsa44),
        "65" => Ok(Set::Dsa65),
        "87" => Ok(Set::Dsa87),
        _ => Err("expected 44, 65 or 87"),
    }
}

pub(crate) fn name(set: Set) -> &'static str {
    match set {
        Set::Dsa44 => "ML-DSA-44",
        Set::Dsa65 => "ML-DSA-65",
        Set::Dsa87 => "ML-DSA-87",
    }
}

pub(crate) fn count(claims: &LocalClaims, set: Set) -> usize {
    match set {
        Set::Dsa44 => claims.legacy.mldsa.len(),
        Set::Dsa65 => claims.dsa65.len(),
        Set::Dsa87 => claims.dsa87.len(),
    }
}

// Each cached leaf has one ML-DSA lane. Its set is part of the cache key.
pub(crate) fn swap_cache_lane(claims: &mut LocalClaims, set: Set) {
    match set {
        Set::Dsa44 => {}
        Set::Dsa65 => std::mem::swap(&mut claims.legacy.mldsa, &mut claims.dsa65),
        Set::Dsa87 => std::mem::swap(&mut claims.legacy.mldsa, &mut claims.dsa87),
    }
}

pub(crate) enum Inputs {
    Small(Vec<[u8; mldsa_gkr::SIGNED_RECORD_BYTES]>),
    Wide(Native, Vec<Vec<u8>>),
}

impl Inputs {
    pub(crate) fn new(set: Set, leaf: usize, count: usize) -> Option<Self> {
        let indices = leaf * count..(leaf + 1) * count;
        (count > 0).then(|| match set {
            Set::Dsa44 => Self::Small(
                indices
                    .map(|i| signed_record::<MlDsa44>(i).try_into().unwrap())
                    .collect(),
            ),
            Set::Dsa65 => Self::Wide(Native::Dsa65, indices.map(signed_record::<MlDsa65>).collect()),
            Set::Dsa87 => Self::Wide(Native::Dsa87, indices.map(signed_record::<MlDsa87>).collect()),
        })
    }

    pub(crate) fn prove(&self) -> Vec<u8> {
        let _span = tracing::info_span!("inner proof").entered();
        match self {
            Self::Small(rows) => mldsa_gkr::prove(rows, usize::MAX),
            Self::Wide(set, rows) => {
                let signed: Vec<_> = rows.iter().map(|r| entry::Signed::parse(*set, r).unwrap()).collect();
                entry::prove(&signed, usize::MAX)
            }
        }
        .expect("ML-DSA inner proof")
    }

    pub(crate) fn verify(&self, proof: &[u8]) {
        match self {
            Self::Small(rows) => {
                let records: Vec<_> = rows.iter().map(mldsa_gkr::Record::from).collect();
                mldsa_gkr::verify(&records, proof, usize::MAX)
            }
            Self::Wide(set, rows) => {
                let records: Vec<_> = rows
                    .iter()
                    .map(|r| entry::Signed::parse(*set, r).unwrap().record())
                    .collect();
                entry::verify(&records, proof, usize::MAX)
            }
        }
        .expect("inner proof verifies");
    }

    pub(crate) fn records(&self) -> Vec<&[u8]> {
        match self {
            Self::Small(rows) => rows.iter().map(|r| Set::Dsa44.record(r).unwrap()).collect(),
            Self::Wide(set, rows) => {
                let set = match set {
                    Native::Dsa65 => Set::Dsa65,
                    Native::Dsa87 => Set::Dsa87,
                };
                rows.iter().map(|r| set.record(r).unwrap()).collect()
            }
        }
    }
}

pub(crate) fn batch<'a>(set: Set, records: &'a [&'a [u8]], proof: &'a [u8]) -> CommonBatch<'a> {
    CommonBatch {
        set,
        records,
        proof,
        available_bytes: usize::MAX,
    }
}

#[test]
fn sets_use_distinct_keys_and_the_library_limits() {
    for (set, max) in [
        (Set::Dsa44, mldsa_gkr::schedule::MAX_COUNT),
        (Set::Dsa65, entry::max_count(Native::Dsa65)),
        (Set::Dsa87, entry::max_count(Native::Dsa87)),
    ] {
        check_count(set, max);
        assert!(set.preflight(max + 1).is_err());
        let first = Inputs::new(set, 0, 2).unwrap();
        let second = Inputs::new(set, 1, 2).unwrap();
        assert_eq!(first.records(), Inputs::new(set, 0, 2).unwrap().records());
        let keys: std::collections::HashSet<_> = first
            .records()
            .into_iter()
            .chain(second.records())
            .map(|r| &r[..set.sizes().0])
            .collect();
        assert_eq!(keys.len(), 4);
    }
}

#[cfg(test)]
use mldsa_test_fixtures as fixtures;

#[test]
fn benchmark_signatures_follow_the_fixture_format() {
    use ml_dsa::{EncodedVerifyingKey, Signature, VerifyingKey};

    let first: [u8; mldsa_gkr::SIGNED_RECORD_BYTES] = signed_record::<MlDsa44>(0).try_into().unwrap();
    let second: [u8; mldsa_gkr::SIGNED_RECORD_BYTES] = signed_record::<MlDsa44>(1).try_into().unwrap();
    assert_eq!(first.as_slice(), signed_record::<MlDsa44>(0));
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
