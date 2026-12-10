//! The aggregate, its wire format and its native verification.

use super::deferred::DeferredBytecodeClaim;
use super::guest::GuestMode;
use super::statement::digest_for;
use claims::AggregateClaims;
use lean_vm_core::cpu::public_input_bytes;
use primitives::field::F128;

/// A proof of some [`AggregateClaims`], which travel separately: [`Self::verify`] checks it against
/// the claims the receiver expects.
#[derive(Clone, Debug)]
pub struct AggregateProof {
    /// The deferred bytecode claim, its point `bytecode_vars()` long: [`Self::verify`] checks its value last.
    pub(super) defer: DeferredBytecodeClaim,
    pub(super) proof: Vec<u8>,
    pub(super) mode: GuestMode,
}

// Wire format: the deferred claim (each coordinate of its point, then its value, as two u64 limbs, all little-endian),
// then the VM proof, the rest of the bytes. The point's length is the guest's `bytecode_vars()`, so it is not sent.

pub(super) fn encode(defer: &DeferredBytecodeClaim, proof: &[u8]) -> Vec<u8> {
    let words = defer.to_words();
    let claim = words.iter().flat_map(|x| x.to_limbs()).flat_map(u64::to_le_bytes);
    claim.chain(proof.iter().copied()).collect()
}

/// The deferred claim, its point `vars` long, and the VM proof's bytes, `None` if the bytes are shorter than the claim.
pub(super) fn decode(bytes: &[u8], vars: usize) -> Option<(DeferredBytecodeClaim, &[u8])> {
    let (limbs, proof) = bytes.split_at_checked((vars + 1) * 16)?;
    let word = |[c0, c1]: &[[u8; 8]; 2]| F128::new(u64::from_le_bytes(*c0), u64::from_le_bytes(*c1));
    let (value, point) = limbs.as_chunks::<8>().0.as_chunks::<2>().0.split_last()?;
    let defer = DeferredBytecodeClaim {
        bytecode_point: point.iter().map(word).collect(),
        bytecode_value: word(value),
    };
    Some((defer, proof))
}

/// Whether each list is strictly sorted, so that no claim counts twice.
pub(super) fn is_sorted(claims: &AggregateClaims) -> bool {
    claims.lean_xmss.windows(2).all(|w| w[0] < w[1])
        && claims.lean_sphincs.windows(2).all(|w| w[0] < w[1])
        && claims.mldsa.windows(2).all(|w| w[0] < w[1])
}

impl AggregateProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        encode(&self.defer, &self.proof)
    }

    /// Split the bytes into the deferred claim and the proof, `None` if they are shorter than the claim. This does not
    /// verify: call [`Self::verify`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode_for(GuestMode::Stock, bytes)
    }

    /// Read the target proof envelope for a tree built by `aggregate_mldsa`.
    /// Verify the proof against the expected claims with `verify`.
    pub fn from_mldsa_bytes(bytes: &[u8]) -> Option<Self> {
        Self::decode_for(GuestMode::Mldsa, bytes)
    }

    fn decode_for(mode: GuestMode, bytes: &[u8]) -> Option<Self> {
        let (defer, proof) = decode(bytes, mode.bytecode_vars())?;
        Some(Self {
            defer,
            proof: proof.to_vec(),
            mode,
        })
    }

    /// Whether this proves `claims`: the lists are sorted, the stark proof is valid, and the deferred claim holds.
    pub fn verify(&self, claims: &AggregateClaims) -> bool {
        if !is_sorted(claims) || (self.mode == GuestMode::Stock && !claims.mldsa.is_empty()) {
            return false;
        }
        let public_input = public_input_bytes(&digest_for(self.mode, claims, &self.defer));
        if let Err(error) = verifier::verify_execution(self.mode.program().bytecode(), &public_input, &self.proof) {
            tracing::debug!(%error, "the proof does not verify");
            return false;
        }
        // Last, so that only a valid proof buys this pass over the bytecode, at a point the sender chose.
        DeferredBytecodeClaim::evaluate(self.mode, self.defer.bytecode_point.clone()) == self.defer
    }
}
