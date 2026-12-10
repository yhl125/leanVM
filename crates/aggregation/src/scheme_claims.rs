//! EIP-8288 projection for the signature schemes carried by dependency triples.

use super::{AggregateClaims, AggregateError};
use lean_sphincs::LeanSphincsPublicKey;

/// The ML-DSA-44 dependency scheme byte.
pub const MLDSA_EIP_SCHEME_ID: u8 = 0x12;
const LEAN_SPHINCS_EIP_SCHEME_ID: u8 = 0x10;

/// Scheme, message and verification-key hash in dependency field order.
pub type EipDependency = ([u8; 32], [u8; 32], [u8; 32]);

fn scheme_word(scheme: u8) -> [u8; 32] {
    let mut word = [0; 32];
    word[31] = scheme;
    word
}

/// Convert dependencies to sorted, unique claims. The message is the supplied data hash.
pub fn claims_from_eip_dependencies(dependencies: &[EipDependency]) -> Result<AggregateClaims, AggregateError> {
    let mut claims = AggregateClaims::default();
    for &(scheme, message, key) in dependencies {
        match scheme.split_last() {
            Some((&LEAN_SPHINCS_EIP_SCHEME_ID, prefix)) if prefix == [0; 31] => {
                claims
                    .lean_sphincs
                    .push((LeanSphincsPublicKey::from_bytes(&key), message));
            }
            Some((&MLDSA_EIP_SCHEME_ID, prefix)) if prefix == [0; 31] => claims.mldsa.push((key, message)),
            _ => return Err(AggregateError::InvalidInput("unsupported dependency scheme")),
        }
    }
    claims.lean_sphincs.sort_unstable();
    claims.lean_sphincs.dedup();
    claims.mldsa.sort_unstable();
    claims.mldsa.dedup();
    Ok(claims)
}

/// Return the sorted, unique dependency triples for the representable claims.
pub fn claims_to_eip_dependencies(claims: &AggregateClaims) -> Result<Vec<EipDependency>, AggregateError> {
    if !claims.lean_xmss.is_empty() || claims.da_commitment.is_some() {
        return Err(AggregateError::InvalidInput("claim has no dependency encoding"));
    }
    let sphincs = claims
        .lean_sphincs
        .iter()
        .map(|(key, message)| (scheme_word(LEAN_SPHINCS_EIP_SCHEME_ID), *message, key.to_bytes()));
    let mldsa = claims
        .mldsa
        .iter()
        .map(|&(key, message)| (scheme_word(MLDSA_EIP_SCHEME_ID), message, key));
    let mut dependencies: Vec<_> = sphincs.chain(mldsa).collect();
    dependencies.sort_unstable();
    dependencies.dedup();
    Ok(dependencies)
}
