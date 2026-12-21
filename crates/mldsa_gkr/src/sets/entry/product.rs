use crate::sets::Batch;
use primitives::field::F192;
// Product trees with factored suffix weights.
use crate::common::fold_pair;
use fiat_shamir_prover::ProverState as Ps;
use primitives::field::F192Unreduced;
use primitives::multilinear::{eq_table, eq_table_serial};
use std::borrow::Cow;
use verifier::{Transcript, VerifierError, sumcheck};

pub type Leaves = [(Vec<F192>, F192); 6];

pub fn prove(ps: &mut Ps, batch: &Batch) -> (F192, Leaves) {
    let beta = ps.sample();
    let trees = crate::kernels::product::trees(batch, beta);
    let roots: Vec<_> = trees.iter().map(|x| x.last().unwrap()[0]).collect();
    assert_eq!(
        roots[0] * roots[1] * roots[2],
        roots[3] * roots[4] * roots[5]
    );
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
                    || (F192::ZERO, F192::ZERO),
                    |b| {
                        let mut c = [F192Unreduced::ZERO; 2];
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
                        vals[i] = std::array::from_fn(|k| {
                            fold_pair(vals[2 * i][k], vals[2 * i + 1][k], x)
                        });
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

pub fn verify(
    tr: &mut Transcript,
    p: usize,
    factors: [(usize, usize); 6],
) -> Result<(F192, Leaves), VerifierError> {
    let beta = F192::from(tr.sample());
    let roots = tr.next_scalars(6)?;
    if roots[0] * roots[1] * roots[2] != roots[3] * roots[4] * roots[5] {
        return Err(VerifierError::KeccakProduct);
    }
    let mut result = Vec::new();
    for (k, mut claim) in roots.into_iter().enumerate() {
        let mut point = vec![];
        for _ in 0..factors[k].1 + p.ilog2() as usize {
            let (x, next) = sumcheck(
                tr,
                claim,
                3,
                &point.iter().copied().map(Some).collect::<Vec<_>>(),
            )?;
            let v = tr.next_scalars(2)?;
            if v[0] * v[1] != next {
                return Err(VerifierError::KeccakProduct);
            }
            let y = tr.sample();
            claim = v[0] + y * (v[0] + v[1]);
            point = [vec![y], x].concat();
        }
        result.push((
            point.into_iter().map(F192::from).collect(),
            F192::from(claim),
        ));
    }
    Ok((beta, result.try_into().unwrap()))
}
