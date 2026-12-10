//! ML-DSA-44 leaf inputs and the advice for its checked guest.

use super::cells::{count, pack_16_bytes};
use super::child::{merkle_cap_depth, merkle_leaf_cells};
use super::guest::GuestMode;
use super::hints::Hints;
use super::leaf_profile::{MLDSA_LEAF_RECORDS, MLDSA_LEVEL0_LANES};
use super::node::{MldsaInput, aggregate_for};
use super::{AggregateClaims, AggregateProof, OutputClaims};
use super::{AggregateError, MldsaClaim};
use fiat_shamir_prover::merkle::{hash_pair, hash_to_scalars, hash_words};
use isa::{Prover, Stats};
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::from_scalar;
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use mldsa_gkr::schedule::{self, Preflight};
use mldsa_gkr::{PUBLIC_KEY_BYTES, RECORD_BYTES};
use primitives::field::F128;
use verifier::Read;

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
        if self.records.len() != MLDSA_LEAF_RECORDS {
            return Err(AggregateError::InvalidInput(
                "ML-DSA record count differs from the compiled leaf",
            ));
        }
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
        push_openings(hints, shape, &read);
        hints.push("inner_stream", read.scalars.into_iter().map(from_scalar).collect());
        hints.push(
            "inner_transposes",
            mldsa_gkr::TRANSPOSE_PAYLOAD
                .chunks_exact(16)
                .map(pack_16_bytes)
                .collect(),
        );
        for (record, &offset) in self.records.iter().zip(offsets) {
            hints.push("inner_record", record.chunks_exact(16).map(pack_16_bytes).collect());
            hints.push("mldsa_raw_index", vec![count(offset)]);
        }
        Ok(())
    }
}

/// Supply each sampled Merkle path and the shared cap to the leaf. A level-0 row is the words
/// the proof transmits, past its leaf image's zeros, which the guest puts there itself.
fn push_openings(hints: &mut Hints, shape: Preflight, read: &Read) {
    for (i, (level, paths)) in shape.levels.iter().zip(&read.openings).enumerate() {
        let depth = level.tree_height();
        let cap = merkle_cap_depth(level.queries, depth);
        let path_depth = depth - cap;
        let mut nodes = vec![[0; 32]; 2 << cap];
        let mut active = vec![F128::ZERO; 1 << cap];
        for opening in paths {
            let leaf: Vec<_> = opening.leaf.iter().map(|word| word.0).collect();
            hints.push("inner_indices", vec![F128::new(opening.leaf_index, 0)]);
            let zeros = if i == 0 { leaf.len() - MLDSA_LEVEL0_LANES } else { 0 };
            hints.push("inner_merkle_leaf_rows", merkle_leaf_cells(&leaf[zeros..], i == 0));
            hints.push(
                "inner_merkle_children",
                opening.siblings[..path_depth]
                    .iter()
                    .flat_map(hash_to_scalars)
                    .collect(),
            );
            let mut node = hash_words(leaf);
            let mut index = (1 << depth) + opening.leaf_index as usize;
            for (height, sibling) in opening.siblings.iter().enumerate() {
                if height >= path_depth {
                    nodes[index] = node;
                    nodes[index ^ 1] = *sibling;
                    active[index >> 1] = F128::ONE;
                }
                node = if index.is_multiple_of(2) {
                    hash_pair(&node, sibling)
                } else {
                    hash_pair(sibling, &node)
                };
                index >>= 1;
            }
            nodes[1] = node;
        }
        hints.push("inner_merkle_caps", nodes.iter().flat_map(hash_to_scalars).collect());
        hints.push("inner_merkle_cap_active", active);
    }
}

/// Aggregate in a tree that permits ML-DSA-44 claims.
/// All children must have been produced by this entry point with the same compiled guest.
pub fn aggregate_mldsa<P: Prover>(
    children: &[(AggregateClaims, AggregateProof)],
    raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    raw_mldsa: Option<MldsaBatch<'_>>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof, Stats), AggregateError> {
    aggregate_for::<P>(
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
