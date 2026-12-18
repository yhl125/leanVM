//! ML-DSA-44 leaf inputs and the advice for its checked guest.

use super::cells::{count, pack_16_bytes};
use super::child::merkle_hints;
use super::guest::GuestMode;
use super::hints::Hints;
use super::leaf_profile::MLDSA_LEVEL0_LANES;
use super::node::{MldsaInput, aggregate_for};
use super::{AggregateClaims, AggregateProof, OutputClaims};
use super::{AggregateError, MldsaClaim};
use isa::Stats;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::from_scalar;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use mldsa_gkr::schedule;
use mldsa_gkr::{PUBLIC_KEY_BYTES, RECORD_BYTES};

/// Ethereum Keccak-256 of the 1,312-byte FIPS 204 public-key encoding.
pub fn mldsa_key_hash(pk: &[u8; PUBLIC_KEY_BYTES]) -> [u8; 32] {
    keccak256::hash(pk)
}

/// Ordered public records and the byte proof of their FIPS 204 verification.
/// A record holds the key, the 32-byte message and the signature's 32-byte challenge prefix.
pub struct MldsaBatch<'a> {
    pub records: &'a [[u8; RECORD_BYTES]],
    pub proof: &'a [u8],
}

impl MldsaInput for MldsaBatch<'_> {
    fn claims(&self) -> Result<Vec<MldsaClaim>, AggregateError> {
        schedule::preflight(self.records.len()).map_err(|_| AggregateError::InvalidInput("ML-DSA position tag"))?;
        Ok(self
            .records
            .iter()
            .map(|record| {
                let (pk, rest) = record.split_first_chunk::<PUBLIC_KEY_BYTES>().unwrap();
                (mldsa_key_hash(pk), *rest.first_chunk().unwrap())
            })
            .collect())
    }

    fn push_hints(&self, hints: &mut Hints, offsets: &[usize]) -> Result<(), AggregateError> {
        let records: Vec<_> = self.records.iter().map(mldsa_gkr::Record::from).collect();
        let shape = schedule::preflight(records.len()).expect("claims checked the shape");
        let read = mldsa_gkr::read_for_leaf(&records, self.proof)
            .map_err(|_| AggregateError::InvalidInput("ML-DSA proof transport"))?;
        // Use the child opening order, including a row and path for every repeated position.
        // Use independent queues for the direct leaf.
        let queries: Vec<_> = shape.levels.iter().map(|l| l.queries).collect();
        let heights: Vec<_> = shape.levels.iter().map(|l| l.tree_height()).collect();
        for (key, cells) in merkle_hints(&queries, &heights, 64 - MLDSA_LEVEL0_LANES, &read.openings) {
            hints.push(&format!("inner_{key}"), cells);
        }
        hints.push("inner_stream", read.scalars.into_iter().map(from_scalar).collect());
        for (record, &offset) in self.records.iter().zip(offsets) {
            hints.push("inner_record", record.chunks_exact(16).map(pack_16_bytes).collect());
            hints.push("mldsa_raw_index", vec![count(offset)]);
        }
        Ok(())
    }
}

/// Aggregate in a tree that permits ML-DSA-44 claims.
/// The direct batch can have 1 through 2^24 ordered records, subject to resource limits.
/// Pass None for no direct records. Children may use different counts.
/// All children must have been produced by this entry point with the same compiled guest.
pub fn aggregate_mldsa(
    children: &[(AggregateClaims, AggregateProof)],
    raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    raw_mldsa: Option<MldsaBatch<'_>>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof, Stats), AggregateError> {
    aggregate_for(
        GuestMode::Mldsa,
        children,
        raw_lean_xmss,
        raw_lean_sphincs,
        raw_mldsa.as_ref().map(|batch| batch as &dyn MldsaInput),
        blobs,
        output,
        log_inv_rate,
    )
}

#[cfg(test)]
#[path = "../tests/support/deferred.rs"]
mod deferred_regression;
