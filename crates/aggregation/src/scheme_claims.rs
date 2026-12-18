//! EIP-8288 projection for the signature schemes carried by dependency triples.

use super::{AggregateClaims, AggregateError};

/// The ML-DSA-44 dependency scheme byte.
pub const MLDSA_EIP_SCHEME_ID: u8 = 0x12;

/// Scheme, message and verification-key hash in dependency field order.
pub type EipDependency = ([u8; 32], [u8; 32], [u8; 32]);

fn scheme_word() -> [u8; 32] {
    let mut word = [0; 32];
    word[31] = MLDSA_EIP_SCHEME_ID;
    word
}

/// Convert dependencies to sorted, unique claims. The message is the supplied data hash.
pub fn claims_from_eip_dependencies(dependencies: &[EipDependency]) -> Result<AggregateClaims, AggregateError> {
    let mut claims = AggregateClaims::default();
    for &(scheme, message, key) in dependencies {
        if scheme != scheme_word() {
            return Err(AggregateError::InvalidInput("unsupported dependency scheme"));
        }
        claims.mldsa.push((key, message));
    }
    claims.mldsa.sort_unstable();
    claims.mldsa.dedup();
    Ok(claims)
}

/// Export sorted, unique ML-DSA triples. Reject the whole set if any claim cannot be represented.
pub fn claims_to_eip_dependencies(claims: &AggregateClaims) -> Result<Vec<EipDependency>, AggregateError> {
    if !claims.lean_xmss.is_empty() || !claims.lean_sphincs.is_empty() || claims.da_commitment.is_some() {
        return Err(AggregateError::InvalidInput("claim has no dependency encoding"));
    }
    let mut dependencies: Vec<_> = claims
        .mldsa
        .iter()
        .map(|&(key, message)| (scheme_word(), message, key))
        .collect();
    dependencies.sort_unstable();
    dependencies.dedup();
    Ok(dependencies)
}
