use crate::parallel;
use crate::witness::batch::Batch;
use stable_primitives::field::F128;
// Product trees with factored suffix weights.
use crate::common::{convert_scalar, fold_pair};
use stable_primitives::field::F128Unreduced;
use stable_primitives::multilinear::{eq_table, eq_table_serial};
use stable_primitives::transcript::ProverState as Ps;
use std::borrow::Cow;
use verifier::{Transcript, VerifierError, grinding_bits, sumcheck};

pub const RHO: [usize; 6] = [13, 9, 7, 12, 6, 10];
pub type Leaves = [(Vec<F128>, F128); 6];

fn packed(value: usize, ord: usize, stream: usize, kind: usize, pos: usize) -> F128 {
    let [value, ord, stream, kind, pos] = [value, ord, stream, kind, pos].map(|n| n as u64);
    F128::new(value | (ord << 23) | (stream << 32) | (kind << 36) | (pos << 40), 0)
}

fn fill_leaves(table: &mut [F128], batch: &Batch, beta: F128, k: usize, pos: usize) {
    let count = table.len();
    let w = &batch.positions[pos];
    match k {
        0 => {
            for stream in 0..16 {
                let mut ord = 0;
                for (u, c) in w.matrix_bytes[stream].chunks_exact(3).enumerate() {
                    let val = usize::from(c[0]) + (usize::from(c[1]) << 8) + (usize::from(c[2] & 127) << 16);
                    if val < (crate::lattice::Q as usize) && ord < 256 {
                        table[u + 512 * stream] = beta + packed(val, ord, stream, 1, pos);
                        ord += 1;
                    }
                }
            }
        }
        1 => {
            let mut ord = 0;
            for (u, &byte) in w.ball_bytes[8..].iter().enumerate() {
                if ord < 39 && byte as usize <= 217 + ord {
                    table[u] = beta + packed(byte.into(), ord, 0, 2, pos);
                    ord += 1;
                }
            }
        }
        2 => {
            let mut row = 0;
            for i in 0..4 {
                for (k, &h) in w.hints[i].iter().enumerate() {
                    if h == 1 {
                        table[row] = beta + packed(k, i, 0, 3, pos);
                        row += 1;
                    }
                }
            }
        }
        3 => {
            for row in 0..count {
                table[row] = beta + packed(w.matrix[row / 256][row % 256] as usize, row % 256, row / 256, 1, pos);
            }
        }
        4 => {
            for (n, &j) in w.ranks.iter().enumerate() {
                table[n] = beta + packed(j.into(), n, 0, 2, pos);
            }
        }
        5 => {
            for row in 0..count {
                if w.hints[row / 256][row % 256] == 1 {
                    table[row] = beta + packed(row % 256, row / 256, 0, 3, pos);
                }
            }
        }
        _ => unreachable!(),
    }
}

fn leaves(batch: &Batch, beta: F128, k: usize) -> Vec<F128> {
    let count = 1 << RHO[k];
    let mut table = parallel::map_collect(batch.p * count, |_| F128::ONE);
    parallel::chunks_mut(&mut table, count, |pos, block| fill_leaves(block, batch, beta, k, pos));
    table
}

pub fn prove(ps: &mut Ps, batch: &Batch) -> (F128, Leaves) {
    ps.grind(grinding_bits((batch.p * 5720) as u128));
    let beta = ps.sample();
    let build_tree = |k| {
        let mut tree = vec![leaves(batch, beta, k)];
        while tree.last().unwrap().len() > 1 {
            let child = tree.last().unwrap();
            let layer = if child.len() >= 2048 {
                parallel::map_collect(child.len() / 2, |i| child[2 * i] * child[2 * i + 1])
            } else {
                child.chunks_exact(2).map(|p| p[0] * p[1]).collect()
            };
            tree.push(layer);
        }
        tree
    };
    // The worker pool cannot dispatch another job from inside a task.
    let trees: Vec<_> = (0..6).map(build_tree).collect();
    let roots: Vec<_> = trees.iter().map(|x| x.last().unwrap()[0]).collect();
    assert_eq!(roots[0] * roots[1] * roots[2], roots[3] * roots[4] * roots[5]);
    ps.add_scalars(&roots);
    let output = std::array::from_fn(|k| {
        let mut point = vec![];
        let mut claim = roots[k];
        for (depth, child) in trees[k].iter().enumerate().rev().skip(1) {
            let pairs = child.as_chunks::<2>().0;
            let mut vals = Cow::Borrowed(pairs);
            for j in 0..point.len() {
                let suffix = &point[j + 1..];
                let (low, high) = suffix.split_at(suffix.len().min(8));
                let low = eq_table_serial(low);
                let high = eq_table(high);
                let (linear, quadratic) = parallel::map_reduce(
                    high.len(),
                    || (F128::ZERO, F128::ZERO),
                    |b| {
                        let mut c = [F128Unreduced::ZERO; 2];
                        for (offset, &weight) in low.iter().enumerate() {
                            let i = 2 * (b * low.len() + offset);
                            let [a, x] = vals[i];
                            let [d, y] = vals[i + 1];
                            let quadratic = (a + d) * (x + y);
                            let linear = if j == 0 {
                                // The parent already stores the products at both endpoints.
                                let parent = &trees[k][depth + 1];
                                parent[i] + parent[i + 1] + quadratic
                            } else {
                                a * y + x * d
                            };
                            c[0] ^= weight.mul_unreduced(linear);
                            c[1] ^= weight.mul_unreduced(quadratic);
                        }
                        (high[b] * c[0].reduce(), high[b] * c[1].reduce())
                    },
                    |a, b| (a.0 + b.0, a.1 + b.1),
                );
                ps.add_scalars(&[linear, quadratic]);
                let x = ps.sample();
                point[j] = x;
                let len = vals.len() / 2;
                if len >= 1024 {
                    vals = Cow::Owned(parallel::map_collect(len, |i| {
                        std::array::from_fn(|k| fold_pair(vals[2 * i][k], vals[2 * i + 1][k], x))
                    }));
                } else {
                    let vals = vals.to_mut();
                    for i in 0..len {
                        vals[i] = std::array::from_fn(|k| fold_pair(vals[2 * i][k], vals[2 * i + 1][k], x));
                    }
                    vals.truncate(len);
                }
            }
            let [a, b] = vals[0];
            ps.add_scalars(&[a, b]);
            let y = ps.sample();
            claim = fold_pair(a, b, y);
            point.insert(0, y);
        }
        (point, claim)
    });
    (beta, output)
}

pub fn verify(tr: &mut Transcript, p: usize) -> Result<(F128, Leaves), VerifierError> {
    tr.grind_check(grinding_bits((p * 5720) as u128))?;
    let beta = convert_scalar(tr.sample());
    let roots = tr.next_scalars(6)?;
    if roots[0] * roots[1] * roots[2] != roots[3] * roots[4] * roots[5] {
        return Err(VerifierError::KeccakProduct);
    }
    let mut result = Vec::new();
    for (k, mut claim) in roots.into_iter().enumerate() {
        let mut point = vec![];
        for _ in 0..RHO[k] + p.ilog2() as usize {
            let (x, next) = sumcheck(tr, claim, 3, &point.iter().copied().map(Some).collect::<Vec<_>>())?;
            let v = tr.next_scalars(2)?;
            if v[0] * v[1] != next {
                return Err(VerifierError::KeccakProduct);
            }
            let y = tr.sample();
            claim = v[0] + y * (v[0] + v[1]);
            point = [vec![y], x].concat();
        }
        result.push((point.into_iter().map(convert_scalar).collect(), convert_scalar(claim)));
    }
    Ok((beta, result.try_into().unwrap()))
}
