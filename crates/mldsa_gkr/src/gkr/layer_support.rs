use super::{DIGIT_BITS, DIGITS, F128, Part, ProverState, SKIP, digit, poly_eval};

pub(super) fn ternary(b: usize) -> usize {
    (0..SKIP).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
}

// Sparse row accumulation splits each byte into two four-bit buckets.
const _: () = assert!(DIGIT_BITS == 8);

#[derive(Clone, Copy, Default)]
pub(super) struct Sums(pub(super) [[u64; 6]; 8]);

impl Sums {
    pub(super) fn merge(mut self, other: Self) -> Self {
        for (x, y) in self.0.as_flattened_mut().iter_mut().zip(other.0.as_flattened()) {
            *x ^= y;
        }
        self
    }
}

pub(super) fn local_round(tables: &[[F128; 4]], kappa: F128) -> [F128; 4] {
    let mut h = [F128::ZERO; 4];
    for pair in tables.as_chunks::<2>().0 {
        let [w, t0, t1, t2] = std::array::from_fn(|k| (pair[0][k], pair[0][k] + pair[1][k]));
        let u = (kappa + t1.0, t1.1);
        let a = [
            kappa * t0.0 + u.0 * t2.0,
            kappa * t0.1 + u.0 * t2.1 + u.1 * t2.0,
            u.1 * t2.1,
        ];
        h[0] += w.0 * a[0];
        h[1] += w.0 * a[1] + w.1 * a[0];
        h[2] += w.0 * a[2] + w.1 * a[1];
        h[3] += w.1 * a[2];
    }
    h
}

pub(super) fn bind(ps: &mut ProverState, coeffs: &[F128; 3], value: &mut F128, point: &mut Vec<F128>) -> F128 {
    ps.add_round_poly(coeffs, true);
    let challenge = ps.sample();
    *value = poly_eval(coeffs, challenge);
    point.push(challenge);
    challenge
}

/// The coefficients of a round polynomial `h` from its values at `0` and infinity:
/// `(1 + r) h(0) + r h(1) = value` gives the value at one.
pub(super) fn round_coefficients(zero: F128, infinity: F128, value: F128, r: F128) -> [F128; 3] {
    let (c0, quadratic) = (zero, infinity);
    // value = c0 + r (linear + quadratic).
    let linear = (value + c0) * r.inv() + quadratic;
    [c0, linear, quadratic]
}

pub(super) struct SparseGroups {
    order: Vec<Vec<u16>>,
    starts: Vec<[u16; (1 << DIGIT_BITS) + 1]>,
}

impl SparseGroups {
    pub(super) fn new(weights: &[F128]) -> Self {
        let mut order = vec![vec![0u16; weights.len()]; DIGITS];
        let mut starts = vec![[0u16; (1 << DIGIT_BITS) + 1]; DIGITS];
        for (d, (order, starts)) in order.iter_mut().zip(&mut starts).enumerate() {
            let digits: Vec<usize> = weights.iter().map(|&w| digit(w, d)).collect();
            for &v in &digits {
                starts[v + 1] += 1;
            }
            for v in 0..1 << DIGIT_BITS {
                starts[v + 1] += starts[v];
            }
            let mut next = *starts;
            for (p, &v) in digits.iter().enumerate() {
                order[next[v] as usize] = p as u16;
                next[v] += 1;
            }
        }
        Self { order, starts }
    }
}

impl SparseGroups {
    pub(super) fn live_buckets(&self) -> Vec<Vec<(usize, std::ops::Range<usize>)>> {
        self.starts
            .iter()
            .map(|starts| {
                starts
                    .windows(2)
                    .enumerate()
                    .skip(1)
                    .filter_map(|(v, pair)| {
                        let (start, end) = (pair[0] as usize, pair[1] as usize);
                        (start != end).then_some((v, start..end))
                    })
                    .collect()
            })
            .collect()
    }

    pub(super) fn add_sparse_rows(
        &self,
        payloads: &[Part],
        rows: &mut [Part; 128],
        live: &[Vec<(usize, std::ops::Range<usize>)>],
    ) {
        for ((rows, order), buckets) in rows
            .as_chunks_mut::<DIGIT_BITS>()
            .0
            .iter_mut()
            .zip(&self.order)
            .zip(live)
        {
            let mut low = [Part::ZERO; 16];
            let mut high = [Part::ZERO; 16];
            for (v, range) in buckets {
                let mut acc = Part::ZERO;
                for &p in &order[range.clone()] {
                    // SAFETY: order was built from the payload positions.
                    acc.add(unsafe { payloads.get_unchecked(p as usize) });
                }
                low[v & 15].add(&acc);
                high[v >> 4].add(&acc);
            }
            for (sums, rows) in [&mut low, &mut high].into_iter().zip(rows.as_chunks_mut::<4>().0) {
                for (i, row) in rows.iter_mut().enumerate().rev() {
                    let (low, high) = sums[..2 << i].split_at_mut(1 << i);
                    let mut acc = Part::ZERO;
                    for (low, high) in low.iter_mut().zip(&*high) {
                        acc.add(high);
                        low.add(high);
                    }
                    *row = acc;
                }
            }
        }
    }
}
