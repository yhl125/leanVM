use super::{BLOCK_WORDS, Bits, DIGIT_BITS, DIGITS, F192, PART_WORDS, Part, ProverState, SKIP, digit, poly_eval};

pub(super) fn ternary(b: usize) -> usize {
    (0..SKIP).fold(0, |acc, k| acc + (b >> k & 1) * 3usize.pow(k as u32))
}

// Sparse row accumulation splits each byte into two four-bit buckets.
const _: () = assert!(DIGIT_BITS == 8);

#[derive(Clone, Copy, Default)]
pub(super) struct Sums(pub(super) [[u64; 12]; 8]);

impl Sums {
    pub(super) fn merge(mut self, other: Self) -> Self {
        for (x, y) in self.0.as_flattened_mut().iter_mut().zip(other.0.as_flattened()) {
            *x ^= y;
        }
        self
    }
}

pub(super) fn local_round(tables: &[[F192; 4]], kappa: F192) -> [F192; 4] {
    let mut h = [F192::ZERO; 4];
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

pub(super) fn bind(ps: &mut ProverState, coeffs: &[F192; 3], value: &mut F192, point: &mut Vec<F192>) -> F192 {
    ps.add_round_poly(coeffs, true);
    let challenge = ps.sample();
    *value = poly_eval(coeffs, challenge);
    point.push(challenge);
    challenge
}

/// The coefficients of a round polynomial `h` from its values at `0` and infinity:
/// `(1 + r) h(0) + r h(1) = value` gives the value at one.
pub(super) fn round_coefficients(zero: F192, infinity: F192, value: F192, r: F192) -> [F192; 3] {
    let (c0, quadratic) = (zero, infinity);
    // value = c0 + r (linear + quadratic).
    let linear = (value + c0) * r.inv() + quadratic;
    [c0, linear, quadratic]
}

// Raw blocks have eight words, whereas a packed product part on Arm has six.
pub(super) trait Payload: Copy + Send {
    const ZERO: Self;
    const WORDS: usize;
    fn add(&mut self, other: &Self);
    fn word(&self, i: usize) -> u64;
}

impl Payload for Part {
    const ZERO: Self = Part::ZERO;
    const WORDS: usize = PART_WORDS;
    fn add(&mut self, other: &Self) {
        Part::add(self, other);
    }
    fn word(&self, i: usize) -> u64 {
        self.0[i]
    }
}

impl Payload for Bits {
    const ZERO: Self = [0; BLOCK_WORDS];
    const WORDS: usize = BLOCK_WORDS;
    fn add(&mut self, other: &Self) {
        #[cfg(target_arch = "aarch64")]
        {
            use core::arch::aarch64::*;
            const _: () = assert!(BLOCK_WORDS.is_multiple_of(2));
            for (x, y) in self.as_chunks_mut::<2>().0.iter_mut().zip(other.as_chunks::<2>().0) {
                // SAFETY: each slice contains both lanes and NEON is baseline on AArch64.
                unsafe {
                    let v = veorq_u64(vld1q_u64(x.as_ptr()), vld1q_u64(y.as_ptr()));
                    vst1q_u64(x.as_mut_ptr(), v);
                }
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        for (x, y) in self.iter_mut().zip(other) {
            *x ^= y;
        }
    }
    fn word(&self, i: usize) -> u64 {
        self[i]
    }
}

pub(super) struct SparseGroups {
    order: Vec<Vec<u16>>,
    starts: Vec<[u16; (1 << DIGIT_BITS) + 1]>,
}

impl SparseGroups {
    pub(super) fn new(weights: &[F192]) -> Self {
        let mut order = vec![vec![0u16; weights.len()]; DIGITS];
        let mut starts = vec![[0u16; (1 << DIGIT_BITS) + 1]; DIGITS];
        let mut digits = Vec::with_capacity(weights.len());
        for (d, (order, starts)) in order.iter_mut().zip(&mut starts).enumerate() {
            digits.clear();
            digits.extend(weights.iter().map(|&w| digit(w, d)));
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

// A short record consists of the digit followed by a fixed number of payload positions.
pub(super) struct Buckets {
    positions: usize,
    records: Vec<u16>,
    ends: [usize; 16],
    long: Vec<(usize, std::ops::Range<usize>)>,
}

impl Buckets {
    #[inline(always)]
    fn add<const N: usize, P: Payload>(&self, payloads: &[P], low: &mut [P; 16], high: &mut [P; 16]) {
        let start = if N == 2 { 0 } else { self.ends[N - 3] };
        for record in self.records[start..self.ends[N - 2]].as_chunks::<N>().0 {
            let v = record[0] as usize;
            let mut acc = payloads[record[1] as usize];
            for &index in &record[2..] {
                // SAFETY: records copy positions from the same order as the long buckets.
                acc.add(unsafe { payloads.get_unchecked(index as usize) });
            }
            low[v & 15].add(&acc);
            high[v >> 4].add(&acc);
        }
    }
}

impl SparseGroups {
    pub(super) fn live_buckets(&self) -> Vec<Buckets> {
        self.starts
            .iter()
            .zip(&self.order)
            .map(|(starts, order)| {
                let mut buckets = Vec::with_capacity(starts.len() - 2);
                for (v, pair) in starts.windows(2).enumerate().skip(1) {
                    if pair[0] != pair[1] {
                        buckets.push((v, pair[0] as usize..pair[1] as usize));
                    }
                }
                buckets.sort_unstable_by_key(|(_, range)| range.len());
                let mut buckets = buckets.into_iter().peekable();
                let mut records = Vec::with_capacity(order.len() + buckets.len());
                let ends = std::array::from_fn(|k| {
                    while let Some((v, range)) = buckets.next_if(|(_, r)| r.len() == k + 1) {
                        records.push(v as u16);
                        records.extend_from_slice(&order[range]);
                    }
                    records.len()
                });
                Buckets {
                    positions: order.len(),
                    records,
                    ends,
                    long: buckets.collect(),
                }
            })
            .collect()
    }

    pub(super) fn add_sparse_rows<P: Payload>(&self, payloads: &[P], rows: &mut [P; 192], live: &[Buckets]) {
        assert_eq!(payloads.len(), self.order[0].len());
        for ((rows, order), buckets) in rows
            .as_chunks_mut::<DIGIT_BITS>()
            .0
            .iter_mut()
            .zip(&self.order)
            .zip(live)
        {
            let mut low = [P::ZERO; 16];
            let mut high = [P::ZERO; 16];
            assert_eq!(buckets.positions, payloads.len());
            macro_rules! add_records {
                ($($n:literal),*) => { $(buckets.add::<$n, P>(payloads, &mut low, &mut high);)* };
            }
            add_records!(2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17);
            for (v, range) in &buckets.long {
                let (&first, rest) = order[range.clone()].split_first().unwrap();
                let mut acc = payloads[first as usize];
                for &p in rest {
                    // SAFETY: order was built from the payload positions.
                    acc.add(unsafe { payloads.get_unchecked(p as usize) });
                }
                low[v & 15].add(&acc);
                high[v >> 4].add(&acc);
            }
            for (sums, rows) in [&mut low, &mut high].into_iter().zip(rows.as_chunks_mut::<4>().0) {
                for (i, row) in rows.iter_mut().enumerate().rev() {
                    let (low, high) = sums[..2 << i].split_at_mut(1 << i);
                    let mut acc = P::ZERO;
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
