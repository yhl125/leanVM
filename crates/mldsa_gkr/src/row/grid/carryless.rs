//! Binary polynomials in the batching challenge. Only the final evaluation
//! and the gate-word offset use extension-field arithmetic.
use super::*;
use crate::parallel;
use stable_primitives::field::lanes::mul_wide;
use std::cell::RefCell;

struct Basis {
    alpha: F128,
    inverse: Vec<[F128; 256]>,
    forward: Vec<[F128; 256]>,
}

fn bits(x: F128) -> u128 {
    u128::from(x)
}

impl Basis {
    fn new(alpha: F128) -> Self {
        assert_ne!(alpha.to_limbs()[1], 0);
        let powers = powers(alpha, 192);
        let mut pivots = [(0u128, 0u128); 128];
        for (i, &power) in powers[..128].iter().enumerate() {
            let (mut x, mut combination) = (bits(power), 1 << i);
            loop {
                assert_ne!(x, 0, "dependent challenge powers");
                let p = &mut pivots[x.ilog2() as usize];
                if p.0 == 0 {
                    *p = (x, combination);
                    break;
                }
                x ^= p.0;
                combination ^= p.1;
            }
        }
        let inverse = (0..16)
            .map(|byte| {
                let images: [F128; 8] = std::array::from_fn(|bit| {
                    let mut x = 1u128 << (8 * byte + bit);
                    let mut combination = 0;
                    while x != 0 {
                        let (v, c) = pivots[x.ilog2() as usize];
                        x ^= v;
                        combination ^= c;
                    }
                    F128::new(combination as u64, (combination >> 64) as u64)
                });
                byte_sums(&images)
            })
            .collect();
        Self {
            alpha,
            inverse,
            forward: powers.chunks_exact(8).map(byte_sums).collect(),
        }
    }

    fn encode(&self, x: F128) -> F128 {
        self.inverse
            .iter()
            .zip(bits(x).to_le_bytes())
            .map(|(t, b)| t[b as usize])
            .sum()
    }

    fn evaluate(&self, poly: [u64; 3]) -> F128 {
        self.forward
            .iter()
            .zip(poly.into_iter().flat_map(u64::to_le_bytes))
            .map(|(t, b)| t[b as usize])
            .sum()
    }
}

// Accumulator::build visits each instance on the proof's calling thread.
thread_local! { static BASIS: RefCell<Option<Basis>> = const { RefCell::new(None) }; }

use experimental_keccak_gkr::witness::transpose64_portable as transpose64;

pub(super) fn grid(
    b: &Batch,
    inst: usize,
    nodes: &Nodes,
    width: usize,
    plan: &dense::Plan,
    weights: &[F128],
    tail: &[F128],
    public: &[Vec<u64>],
    alpha: F128,
) -> Vec<F128> {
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
            *slot = Some(Basis::new(alpha));
        }
        let basis = slot.as_ref().unwrap();
        let encoded = parallel::map_collect(tail.len(), |i| basis.encode(tail[i]));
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
            let mut partial = vec![[0u64; 3]; mixed * words.len()];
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
                        let lo = mul_wide(product, e.c0);
                        let hi = mul_wide(product, e.to_limbs()[1]);
                        p[0] ^= lo as u64;
                        p[1] ^= (lo >> 64) as u64 ^ hi as u64;
                        p[2] ^= (hi >> 64) as u64;
                    }
                }
            }
            partial
        });
        parallel::map_collect(mixed, |k| {
            words
                .iter()
                .enumerate()
                .map(|(w, &(_, _, factor))| {
                    let mut poly = [0; 3];
                    for part in &partials {
                        for (dst, v) in poly.iter_mut().zip(part[w * mixed + k]) {
                            *dst ^= v;
                        }
                    }
                    factor * basis.evaluate(poly)
                })
                .sum()
        })
    })
}
