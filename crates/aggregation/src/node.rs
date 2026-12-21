//! The entry point that proves one node of an aggregation tree. The witness streams it pushes, and their order, are
//! transcribed in Lean as `formal/Spec/Guest/Prover.lean`'s `honestPushes`, and its checks, their order and errors, and
//! the claims it publishes as `formal/Spec/Aggregate.lean`'s `assemble`: a change here lands there too.

use super::cells::{count, symbol};
use super::child::gen_verify;
use super::coverage::plan_coverage;
use super::deferred::{DeferredBytecodeClaim, aggregate_deferred_claims, bytecode_sums};
use super::error::AggregateError;
use super::guest::GuestMode;
#[cfg(test)]
use super::hints::{FORGE, REFUSAL};
use super::hints::{Hints, lean_sphincs_hints, lean_xmss_hints};
use super::multiset::{LocalClaims, SETS, Set};
use super::proof::AggregateProof;
use super::statement::{
    CLAIM_CELLS, Lists, lean_sphincs_claim_cells, lean_xmss_claim_cells, list_split, mldsa_claim_cells,
};
use super::{AggregateClaims, MAX_LOG_INV_RATE, MAX_RECURSIONS, MIN_LOG_INV_RATE, OutputClaims};
use dispatch::TieredProver;
use fiat_shamir_prover::merkle::hash_to_scalars;
use isa::Stats;
use lean_da::CELLS_PER_ROW;
use lean_sphincs::{LeanSphincsPublicKey, LeanSphincsSignature};
use lean_vm_core::cpu::{from_scalar, public_input_bytes, to_scalar};
use lean_xmss::{LeanXmssPublicKey, LeanXmssSignature};
use primitives::field::F192;
use std::sync::{Mutex, PoisonError};

/// Aggregate leanXMSS and leanSPHINCS signatures, blobs and the claims of child proofs, also returning the prover's
/// statistics (what the CLI's benchmarks report).
///
/// - `children`: at most [`MAX_RECURSIONS`], each with its claims.
/// - `raw_lean_xmss`, `raw_lean_sphincs`: `(public_key, message, signature)`, in any order.
/// - `blobs`: the encoded blobs, if any ([`lean_da::BlobMatrix`]).
/// - `output`: which covered claims the proof attests.
/// - `log_inv_rate`: the code rate's log, in [`MIN_LOG_INV_RATE`]..=[`MAX_LOG_INV_RATE`];
///   higher gives smaller proof size but slower proving time.
///
/// Calls run one at a time: a second waits for the first. Of several signatures on one claim, the first in the given
/// order is the one used, valid or not.
///
/// # WARNING
/// - Children must be valid, checked with [`AggregateProof::verify`]: an invalid one can make proving fail.
/// - Call [`TieredProver::init`] once before the first.
pub fn aggregate(
    children: &[(AggregateClaims, AggregateProof)],
    raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    blobs: Option<&lean_da::BlobMatrix>,
    output: OutputClaims,
    log_inv_rate: usize,
) -> Result<(AggregateClaims, AggregateProof, Stats), AggregateError> {
    let declare = match output {
        OutputClaims::All => None,
        OutputClaims::Only(claims) => Some(Lists::Stock(claims)),
    };
    let children = children.iter().map(|(c, p)| (Lists::Stock(c), p));
    let (claims, proof, stats) = prove_node(
        GuestMode::Stock,
        children,
        raw_lean_xmss,
        raw_lean_sphincs,
        None,
        blobs,
        declare,
        log_inv_rate,
    )?;
    Ok((claims.legacy, proof, stats))
}

/// The raw ML-DSA adapter supplies the ordered claim keys and advice for its guest check.
pub(super) trait MldsaInput {
    fn set(&self) -> Set;

    fn claims(&self) -> Result<Vec<super::MldsaClaim>, AggregateError>;
    fn push_hints(&self, hints: &mut Hints, offsets: &[usize]) -> Result<(), AggregateError>;
}

/// Prove one node with the common image. Pass no batch for a merge, and no
/// requested claims for the full union. Children must use this image and version.
/// Initialize the prover as for `aggregate`.
#[cfg(not(leanvm_guest_export))]
pub fn aggregate_common(
    children: &[(LocalClaims, super::CommonProof)],
    raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    raw_mldsa: Option<super::CommonBatch<'_>>,
    blobs: Option<&lean_da::BlobMatrix>,
    declare: Option<&LocalClaims>,
    log_inv_rate: usize,
) -> Result<(LocalClaims, super::CommonProof, Stats), AggregateError> {
    let children = children.iter().map(|(c, p)| (Lists::Common(c), &p.0));
    let (claims, proof, stats) = prove_node(
        GuestMode::Common,
        children,
        raw_lean_xmss,
        raw_lean_sphincs,
        raw_mldsa.as_ref().map(|batch| batch as &dyn MldsaInput),
        blobs,
        declare.map(Lists::Common),
        log_inv_rate,
    )?;
    Ok((claims, super::CommonProof(proof), stats))
}

fn prove_node<'a>(
    mode: GuestMode,
    children: impl ExactSizeIterator<Item = (Lists<'a>, &'a AggregateProof)>,
    mut raw_lean_xmss: Vec<(LeanXmssPublicKey, lean_xmss::Message, LeanXmssSignature)>,
    mut raw_lean_sphincs: Vec<(LeanSphincsPublicKey, lean_sphincs::Message, LeanSphincsSignature)>,
    raw_mldsa: Option<&dyn MldsaInput>,
    blobs: Option<&lean_da::BlobMatrix>,
    declare: Option<Lists>,
    log_inv_rate: usize,
) -> Result<(LocalClaims, AggregateProof, Stats), AggregateError> {
    // Two proofs at once would share the pool and hold both proofs' memory.
    static PROVING: Mutex<()> = Mutex::new(());
    let _proving = PROVING.lock().unwrap_or_else(PoisonError::into_inner);
    // Proving checks the rate too, but only after the witness is built.
    if !(MIN_LOG_INV_RATE..=MAX_LOG_INV_RATE).contains(&log_inv_rate) {
        return Err(AggregateError::InvalidInput("log_inv_rate out of range"));
    }
    if children.len() > MAX_RECURSIONS {
        return Err(AggregateError::InvalidInput("more than MAX_RECURSIONS children"));
    }
    let children: Vec<_> = children.collect();
    // The published root and the guest's slot for it: a child's, or `children.len()` for the node's own, its blobs'
    // or none.
    let own = children.len();
    let (da_pick, da_root) = match (blobs, declare.map(|claims| claims.base().da_commitment)) {
        (Some(matrix), declared) => {
            let root = Some(matrix.commitment());
            if declared.is_some_and(|declared| declared != root) {
                return Err(AggregateError::InvalidInput("a node with blobs publishes their root"));
            }
            (own, root)
        }
        (None, None) => children
            .iter()
            .position(|(claims, _)| claims.base().da_commitment.is_some())
            .map_or((own, None), |i| (i, children[i].0.base().da_commitment)),
        (None, Some(None)) => (own, None),
        (None, Some(root)) => children
            .iter()
            .position(|(claims, _)| claims.base().da_commitment == root)
            .map(|i| (i, root))
            .ok_or(AggregateError::InvalidInput("the requested DA root is not a child's"))?,
    };
    // A root whose digest is zero is published from the node's own slot, which holds zeros without blobs, as
    // `formal/`'s `daPick` does.
    let da_pick = if verifier::da::digest(da_root) == [0; 32] {
        own
    } else {
        da_pick
    };

    // The request's checks, on the claim lists alone, before any costly work.
    if !children.iter().all(|(claims, proof)| {
        proof.mode == mode
            && claims.sorted()
            && (mode != GuestMode::Stock || claims.base().mldsa.is_empty())
            && proof.defer.bytecode_point.len() == mode.bytecode_vars()
    }) {
        return Err(AggregateError::InvalidChild);
    }
    if declare.is_some_and(|claims| !claims.sorted()) {
        return Err(AggregateError::InvalidInput(
            "the requested claim lists are not strictly sorted",
        ));
    }
    let raw_lean_xmss_claims = sorted_claims(&mut raw_lean_xmss);
    let raw_lean_sphincs_claims = sorted_claims(&mut raw_lean_sphincs);
    let raw_mldsa_claims = raw_mldsa.map(MldsaInput::claims).transpose()?.unwrap_or_default();
    let direct = raw_mldsa.map(MldsaInput::set);
    let raw = SETS.map(|set| {
        if Some(set) == direct {
            raw_mldsa_claims.as_slice()
        } else {
            &[]
        }
    });
    if mode == GuestMode::Common {
        let mut slots = raw_lean_xmss.len() + raw_lean_sphincs.len() + raw_mldsa_claims.len();
        for (c, _) in &children {
            slots += c.base().lean_xmss.len()
                + c.base().lean_sphincs.len()
                + c.lanes().iter().map(|lane| lane.len()).sum::<usize>();
        }
        if slots > ((1 << verifier::layout::MAX_LOG_MEMORY) - 1) / CLAIM_CELLS {
            return Err(AggregateError::InvalidInput("claim table exceeds guest memory"));
        }
    }
    let cover = plan_coverage(&raw_lean_xmss_claims, &raw_lean_sphincs_claims, raw, &children, declare)?;
    if cover.lean_xmss.signers.is_empty()
        && cover.lean_sphincs.signers.is_empty()
        && cover.lanes.iter().all(|lane| lane.signers.is_empty())
        && da_root.is_none()
    {
        return Err(AggregateError::InvalidInput("nothing to publish"));
    }

    // The common path verifies each child before building the recursive witness.
    // The stock mode retains its caller-verified replay contract.
    let _span = tracing::info_span!("Replay children").entered();
    let carried_points: Vec<Vec<F192>> = children
        .iter()
        .map(|(_, proof)| proof.defer.bytecode_point.clone())
        .collect();
    let carried_sums = bytecode_sums(mode, &carried_points);
    let carried: Vec<DeferredBytecodeClaim> = carried_points
        .into_iter()
        .zip(&carried_sums)
        .map(|(point, sums)| DeferredBytecodeClaim::from_sums(point, sums))
        .collect();
    // A child's carried value is recomputed from its point: a proof whose value bytes differ is invalid.
    if children
        .iter()
        .zip(&carried)
        .any(|((_, proof), defer)| proof.defer.bytecode_value != defer.bytecode_value)
    {
        return Err(AggregateError::InvalidChild);
    }
    let public_inputs: Vec<[F192; 2]> = children
        .iter()
        .zip(&carried)
        .map(|((claims, _), defer)| claims.digest(mode, defer).ok_or(AggregateError::InvalidChild))
        .collect::<Result<_, _>>()?;
    // One single-threaded replay per worker: nothing inside dispatches.
    let program = mode.program();
    let summaries = TieredProver::map_collect(children.len(), |i| {
        let pi = public_input_bytes(&public_inputs[i]);
        if mode == GuestMode::Common {
            verifier::verify_execution(program.bytecode(), &pi, &children[i].1.proof)
        } else {
            verifier::replay_unchecked(program.bytecode(), &pi, &children[i].1.proof)
        }
    });
    let summaries: Vec<verifier::Summary> = summaries
        .into_iter()
        .collect::<Result<_, _>>()
        .map_err(|_| AggregateError::InvalidChild)?;
    drop(_span);

    let _span = tracing::info_span!("Build witness").entered();
    let mut hints = Hints::default();
    let mut meta = vec![
        count(cover.lean_xmss.signers.len()),
        count(cover.lean_xmss.dups.len()),
        count(raw_lean_xmss.len()),
        count(cover.lean_sphincs.signers.len()),
        count(cover.lean_sphincs.dups.len()),
        count(raw_lean_sphincs.len()),
        count(children.len()),
        count(usize::from(blobs.is_some())),
    ];
    let lanes = match mode {
        GuestMode::Stock => &cover.lanes[..0],
        GuestMode::Common => {
            let tag = direct.map_or(0, |set| set as u64);
            hints.push("direct_tag", vec![F192::new(tag, 0, 0)]);
            &cover.lanes[..]
        }
    };
    for lane in lanes {
        meta.extend([count(lane.signers.len()), count(lane.dups.len()), count(lane.raw.len())]);
    }
    hints.push("meta", meta);
    hints.push("fiat_shamir_iv", mode.iv().to_vec());
    // Lists in the guest's order, leanXMSS first: each one's split, its declared claims, then its duplicates.
    let lists: [Vec<[F192; CLAIM_CELLS]>; 2] = [
        cover.lean_xmss.signers.iter().map(lean_xmss_claim_cells).collect(),
        cover
            .lean_sphincs
            .signers
            .iter()
            .map(lean_sphincs_claim_cells)
            .collect(),
    ];
    let mldsa = lanes
        .iter()
        .map(|lane| lane.signers.iter().map(mldsa_claim_cells).collect());
    for cells in lists.into_iter().chain(mldsa) {
        if !cells.is_empty() {
            hints.push("signers_split", list_split(cells.len()));
        }
        for claim in cells {
            hints.push("claims", claim.to_vec());
        }
    }
    let dups = cover.lean_xmss.dups.iter().map(lean_xmss_claim_cells);
    let dups = dups.chain(cover.lean_sphincs.dups.iter().map(lean_sphincs_claim_cells));
    for claim in dups.chain(lanes.iter().flat_map(|lane| lane.dups.iter().map(mldsa_claim_cells))) {
        hints.push("dup_claims", claim.to_vec());
    }
    // Each slot is hinted as an offset into its scheme's region, which is how one range check keeps a scheme's
    // writers off the other's claims.
    let raw = [
        (
            "raw_index",
            &cover.lean_xmss.raw,
            TieredProver::map_collect(raw_lean_xmss.len(), |i| {
                let (pk, message, sig) = &raw_lean_xmss[i];
                lean_xmss_hints(pk, sig, message)
            }),
        ),
        (
            "sp_raw_index",
            &cover.lean_sphincs.raw,
            TieredProver::map_collect(raw_lean_sphincs.len(), |i| {
                let (pk, message, sig) = &raw_lean_sphincs[i];
                lean_sphincs_hints(pk, sig, message)
            }),
        ),
    ];
    for (name, offsets, signatures) in raw {
        for (&offset, signature) in offsets.iter().zip(signatures) {
            hints.push(name, vec![count(offset)]);
            hints.extend(signature?);
        }
    }

    if let Some(batch) = raw_mldsa {
        let lane = SETS.iter().position(|&set| set == batch.set()).unwrap();
        batch.push_hints(&mut hints, &lanes[lane].raw)?;
    }

    // Each child's fresh claim, the one its verification raises.
    let fresh_points: Vec<Vec<F192>> = summaries
        .iter()
        .map(|summary| summary.bytecode_point.iter().copied().map(from_scalar).collect())
        .collect();
    let fresh_sums = bytecode_sums(mode, &fresh_points);
    let kbc = program.prog.len().trailing_zeros() as usize;
    // Each child's witness is its own, one child per worker: nothing inside dispatches.
    let verified = TieredProver::map_collect(children.len(), |i| gen_verify(kbc, &summaries[i]));
    drop(summaries);
    for (i, ((claims, _), verified)) in children.iter().zip(verified).enumerate() {
        let mut meta = vec![
            count(claims.base().lean_xmss.len()),
            count(claims.base().lean_sphincs.len()),
        ];
        meta.extend(claims.lanes().iter().take(lanes.len()).map(|lane| count(lane.len())));
        hints.push("child_meta", meta);
        let stock = [&cover.lean_xmss.children[i], &cover.lean_sphincs.children[i]];
        for offsets in stock.into_iter().chain(lanes.iter().map(|lane| &lane.children[i])) {
            if offsets.is_empty() {
                continue;
            }
            hints.push("signers_split", list_split(offsets.len()));
            // Strictly increasing slots go as gaps (`child_claim_list_mono`).
            if offsets.is_sorted_by(|a, b| a < b) {
                hints.push("child_mono", vec![count(1)]);
                let mut next = 0;
                for &offset in offsets {
                    hints.push("child_claim_gap", vec![count(offset - next)]);
                    next = offset + 1;
                }
            } else {
                hints.push("child_mono", vec![count(0)]);
                for &offset in offsets {
                    hints.push("child_claim_index", vec![count(offset)]);
                }
            }
        }
        hints.push("child_defer", carried[i].to_words());
        let child_da = verifier::da::digest(claims.base().da_commitment);
        hints.push("child_da", hash_to_scalars(&child_da).to_vec());
        hints.extend(verified?);
    }
    drop(_span);

    let defer = if children.is_empty() {
        let leaf = DeferredBytecodeClaim::leaf_for(mode);
        hints.push("leaf_defer", vec![leaf.bytecode_value]);
        leaf
    } else {
        let _span = tracing::info_span!("Batch deferred claims").entered();
        // Each child's fresh claim, then its carried one: the batch's order.
        let fresh = (fresh_points.into_iter().zip(&fresh_sums))
            .map(|(point, sums)| DeferredBytecodeClaim::from_sums(point, sums));
        let claims: Vec<_> = fresh
            .zip(carried)
            .flat_map(|(fresh, carried)| [fresh, carried])
            .collect();
        let sums = fresh_sums
            .into_iter()
            .zip(carried_sums)
            .flat_map(|(fresh, carried)| [fresh, carried]);
        let (batch_hints, reduced) = aggregate_deferred_claims(mode, &public_inputs, &claims, sums.collect());
        hints.extend(batch_hints);
        reduced
    };

    if let Some(matrix) = blobs {
        let commitment = matrix.commitment();
        hints.push(
            "da_challenge",
            vec![from_scalar(verifier::da::membership_challenge(&commitment))],
        );
        hints.push("da_n_blobs", vec![count(matrix.n_blobs())]);
        // Padding rows are constants the guest bakes, so only the real rows' symbols ride the stream, blob by blob.
        for i in 0..matrix.n_blobs() {
            for j in 0..CELLS_PER_ROW {
                let cell = matrix.cell(i, j).expect("a cell of a blob below n_blobs");
                hints.push("da_symbols", cell.iter().copied().map(symbol).collect());
            }
        }
    }
    hints.push("da_pick", vec![count(da_pick)]);

    let [mldsa, dsa65, dsa87] = cover.lanes;
    let claims = LocalClaims {
        legacy: AggregateClaims {
            lean_xmss: cover.lean_xmss.signers,
            lean_sphincs: cover.lean_sphincs.signers,
            mldsa: mldsa.signers,
            da_commitment: da_root,
        },
        dsa65: dsa65.signers,
        dsa87: dsa87.signers,
    };
    #[cfg(test)]
    if let Some(forge) = FORGE.with(|forge| forge.borrow_mut().take()) {
        forge(&mut hints);
    }
    let lists = if mode == GuestMode::Common {
        Lists::Common(&claims)
    } else {
        Lists::Stock(&claims.legacy)
    };
    let public_input = lists
        .digest(mode, &defer)
        .ok_or(AggregateError::ProvingFailed)?
        .map(|x| to_scalar(&x));
    let (proof, stats) =
        TieredProver::prove(program, &hints.witness(), public_input, log_inv_rate).map_err(|error| {
            tracing::debug!(%error, "proving failed");
            #[cfg(test)]
            REFUSAL.with(|refusal| *refusal.borrow_mut() = Some(error));
            AggregateError::ProvingFailed
        })?;
    let proof = AggregateProof { defer, proof, mode };
    Ok((claims, proof, stats))
}

/// Sort raw signatures on their claims and drop repeats: on the whole (pubkey, message) pair, so a signer may appear
/// once per message, and one claim needs one signature, whatever leaf index a leanXMSS one carries. Returns the claims.
fn sorted_claims<K: Ord + Copy, S, const M: usize>(raw: &mut Vec<(K, [u8; M], S)>) -> Vec<(K, [u8; M])> {
    raw.sort_by_key(|(pk, message, _)| (*pk, *message));
    raw.dedup_by_key(|(pk, message, _)| (*pk, *message));
    raw.iter().map(|(pk, message, _)| (*pk, *message)).collect()
}
