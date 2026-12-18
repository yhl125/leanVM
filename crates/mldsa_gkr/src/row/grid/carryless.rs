//! Binary polynomials in the batching challenge. Only the final evaluation
//! and the gate-word offset use extension-field arithmetic.
use super::*;
use primitives::field::gf2_64::mul_wide;
use std::cell::RefCell;

use keccak_gkr::sparse::{PolyEval, PowerBasis};

struct Basis {
    alpha: F192,
    inverse: PowerBasis,
    forward: PolyEval,
}

impl Basis {
    fn new(alpha: F192) -> Option<Self> {
        let x = alpha;
        Some(Self {
            alpha,
            inverse: PowerBasis::new(x)?,
            forward: PolyEval::new(x, 32),
        })
    }
}

// Accumulator::build visits each instance on the proof's calling thread.
thread_local! { static BASIS: RefCell<Option<Basis>> = const { RefCell::new(None) }; }

use keccak_gkr::witness::transpose64;

pub(super) fn grid(
    b: &Batch,
    inst: usize,
    nodes: &Nodes,
    width: usize,
    plan: &dense::Plan,
    weights: &[F192],
    tail: &[F192],
    public: &[Vec<u64>],
    alpha: F192,
) -> Option<Vec<F192>> {
    let t = &b.tables[inst];
    let groups = (1 << t.rho) / width;
    let mixed = nodes.parents.len();
    let zero = t.columns + t.public;
    let blocks = width.div_ceil(64);
    let stride = zero + 2 + plan.ops.len();
    let words: Vec<_> = plan
        .products
        .chunk_by(|a, b| a.2 + 1 == b.2)
        .flat_map(|run| run.chunks(64))
        .map(|products| {
            let mut left = [zero; 64];
            let mut right = [zero; 64];
            let first = products[0].2;
            for (i, &(l, r, g)) in products.iter().enumerate() {
                assert_eq!(g, first + i);
                left[i] = l;
                right[i] = r;
            }
            (left, right, weights[first])
        })
        .collect();
    BASIS.with_borrow_mut(|slot| {
        if slot.as_ref().is_none_or(|basis| basis.alpha != alpha) {
            *slot = Basis::new(alpha);
        }
        let basis = slot.as_ref()?;
        let encoded = parallel::map_collect(tail.len(), |i| basis.inverse.to_poly(tail[i]));
        // Partition suffixes across workers; each gate word's mixed accumulators
        // stay together throughout its tile. Merge before evaluation.
        let tile = tail.len().div_ceil(4 * parallel::num_threads());
        let partials = parallel::map_collect(tail.len().div_ceil(tile), |part| {
            let start = part * tile;
            let count = tile.min(tail.len() - start);
            let mut forms = vec![0; count * blocks * stride];
            for (s, suffix_forms) in forms.chunks_exact_mut(blocks * stride).enumerate() {
                let suffix = start + s;
                let row = suffix % groups * width;
                for (block, f) in suffix_forms.chunks_exact_mut(stride).enumerate() {
                    fill_forms(f, b, inst, suffix / groups, row + 64 * block, plan, public);
                }
            }
            let mut partial = vec![[0u64; 4]; mixed * words.len()];
            let mut operands = vec![[0u64; 2]; nodes.digits.len()];
            for ((left, right, _), acc) in words.iter().zip(partial.chunks_exact_mut(mixed)) {
                for (suffix_forms, e) in forms.chunks_exact(blocks * stride).zip(&encoded[start..]) {
                    for (block, f) in suffix_forms.chunks_exact(stride).enumerate() {
                        let mut ls = left.map(|j| f[j]);
                        let mut rs = right.map(|j| f[j]);
                        transpose64(&mut ls);
                        transpose64(&mut rs);
                        for ((o, l), r) in operands[64 * block..width].iter_mut().zip(ls).zip(rs) {
                            *o = [l, r];
                        }
                    }
                    for (k, (&(a, b), p)) in nodes.parents.iter().zip(&mut *acc).enumerate() {
                        let [al, ar] = operands[a];
                        let [bl, br] = operands[b];
                        let (l, r) = (al ^ bl, ar ^ br);
                        operands[width + k] = [l, r];
                        let product = l & r;
                        for (j, &limb) in e.iter().enumerate() {
                            let term = mul_wide(product, limb);
                            p[j] ^= term as u64;
                            p[j + 1] ^= (term >> 64) as u64;
                        }
                    }
                }
            }
            partial
        });
        Some(parallel::map_collect(mixed, |k| {
            words
                .iter()
                .enumerate()
                .map(|(w, &(_, _, factor))| {
                    let mut poly = [0; 4];
                    for part in &partials {
                        for (dst, v) in poly.iter_mut().zip(part[w * mixed + k]) {
                            *dst ^= v;
                        }
                    }
                    factor * basis.forward.eval(&poly)
                })
                .sum()
        }))
    })
}
