use crate::common::convert_scalar;
use crate::schedule::{OUT_OF_DOMAIN_GRIND, Preflight, RING_GRIND};
use experimental_pcs::{ring_switch, stack_open, whir};
use experimental_primitives::field::{F64, F128};
use experimental_primitives::transcript::ProverState;
use stable_primitives::field::{F64 as K, F128 as E};
use stable_primitives::transcript::ProverState as StableState;

use stack_open::{RingSwitchClaim, RingSwitchOpen, StackClaim, initial_basis};
// Commit full-width Merkle leaves over the occupied prefix of its padded stack.
pub struct Committed(whir::ProverData, StackClaim, usize);

pub fn commit(ps: &mut StableState, stack: &[K], used: usize, shape: Preflight) -> Committed {
    let log_n = shape.stack_log;
    let lane = stack.len() >> shape.levels[0].folds;
    let prefix = used.next_multiple_of(lane);
    assert!(stack[prefix..].iter().all(|k| k.0 == 0), "stack padding");
    let words = stable_primitives::cast_slice::<_, u64>(&stack[..prefix]);
    let stack = experimental_primitives::cast_slice(words);
    let (root, data) = whir::commit(stack, log_n, shape.levels[0].rate);
    ps.add_root(&root.root);
    ps.grind(OUT_OF_DOMAIN_GRIND as u32);
    let low_point = ps.sample_vec(log_n).into_iter().map(convert_scalar).collect::<Vec<_>>();
    let value = experimental_primitives::multilinear::mle_eval_par(stack, &low_point);
    ps.add_scalar(convert_scalar(value));
    Committed(
        data,
        StackClaim::Point {
            offset: 0,
            low_point,
            value,
        },
        prefix,
    )
}

impl Committed {
    pub fn open(
        self,
        ps: StableState,
        stack: Vec<K>,
        point_a: Vec<E>,
        slices_a: Vec<E>,
        point_b: Vec<E>,
        slices_b: [F128; 64],
        shape: Preflight,
    ) -> Vec<u8> {
        let Self(data, out_of_domain, prefix) = self;
        let mut ps: ProverState = ps.retype();
        let mut stack: Vec<_> = stack.into_iter().map(|k| F64(k.0)).collect();
        let log_n = shape.stack_log;
        let config = shape.whir_config();
        let mut map = || {
            ps.grind(RING_GRIND as u32);
            ring_switch::build_coordinate_weights(&ring_switch::sample_map_challenges(&mut ps))
        };
        let (map_a, map_b) = (map(), map());
        let lambda = ps.sample();
        let claims = [
            (point_b, slices_b.to_vec(), map_b, F128::ONE),
            (
                point_a,
                slices_a.into_iter().map(convert_scalar).collect(),
                map_a,
                lambda,
            ),
        ];
        let mut ring = RingSwitchOpen {
            offset: 0,
            claims: Vec::new(),
        };
        let mut weights = Vec::new();
        let mut target = lambda.square() * out_of_domain.value();
        for (point, slices, map, scale) in claims {
            let point: Vec<_> = point.into_iter().map(convert_scalar).collect();
            let state = ring_switch::prove_prepare(&stack[..1 << point.len()], &point, Some(&slices));
            let out = ring_switch::prove_finish_deferred(state, &map, scale);
            weights.push(out.weight);
            target += out.batched_sumcheck_claim;
            ring.claims.push(RingSwitchClaim {
                suffix_point: point,
                s_hat_v: Some(slices),
            });
        }
        stack.truncate(prefix);
        let initial = initial_basis(
            &stack,
            log_n,
            log_n - config.folds[0],
            &[out_of_domain],
            &[lambda.square()],
            &ring,
            &weights,
        );
        whir::recursive_prover_with_prepared_basis(&config, log_n, stack, initial, target, data, &mut ps);
        ps.into_proof()
    }
}

#[cfg(test)]
#[test]
fn twiddle_tables_cover_the_generated_schedule() {
    for levels in crate::schedule::SCHEDULES {
        for &level in *levels {
            let dimensions = level.tree_height();
            let ntt = experimental_pcs::ntt::AdditiveNttF64::standard(dimensions);
            for layer in 0..dimensions {
                let last_block = (1 << layer) - 1;
                for block in [0, last_block.min((1 << 24) - 1), last_block.min(1 << 24), last_block] {
                    let x = verifier::K((block as u64) << (dimensions - layer));
                    let degree = dimensions - layer - 1;
                    let expected = verifier::Subspace::new(degree).at(x)[degree];
                    assert_eq!(ntt.twiddle(layer, block).0, expected.0);
                }
            }
        }
    }
}
