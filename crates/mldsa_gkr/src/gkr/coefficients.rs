use super::layer_support::{Payload, SparseGroups};
use super::{
    BLOCK_WORDS, Bits, Claim, F192, F192Unreduced, Layer, PACKS, PART, PAYLOAD_BITS, PRODUCT_BITS, Part, SKIP, embed,
    eq_table, mul_wide, rmfe, transpose64,
};

// Contract Boolean payload columns with the factored block and gate weights.
fn weighted_bits<P: Payload>(
    point: &[F192],
    weights: &[F192],
    words: usize,
    fill: impl Fn(usize, usize, &mut [Vec<P>]) + Sync,
) -> Vec<F192> {
    let width = weights.len();
    if width == 0 {
        return vec![F192::ZERO; 64 * words];
    }
    let blocks = 1usize << point.len();
    let tile = (4096 / width)
        .clamp(1, 32)
        .min((blocks / parallel::num_threads()).max(1));
    let (low, high) = point.split_at(tile.ilog2() as usize);
    let tile = 1 << low.len();
    let outer = eq_table(high);
    // Equal gate weights stay equal under every block factor. Combine their payloads
    // once and give the redundant slots digit zero in every pass.
    let mut first = std::collections::HashMap::with_capacity(width);
    let mut merges = Vec::new();
    let mut weights = weights.to_vec();
    for (j, w) in weights.iter_mut().enumerate() {
        let i = *first.entry(w.to_limbs()).or_insert(j);
        if i != j {
            merges.push((i, j));
            *w = F192::ZERO;
        }
    }
    let inner: Vec<_> = eq_table(low)
        .into_iter()
        .flat_map(|w| weights.iter().map(move |&a| w * a))
        .collect();
    let groups = SparseGroups::new(&inner);
    let live = groups.live_buckets();
    let sums = parallel::map_reduce_with_state(
        outer.len(),
        || vec![vec![P::ZERO; inner.len()]; words.div_ceil(P::WORDS)],
        || vec![F192Unreduced::ZERO; 64 * words],
        |payloads, sums, task| {
            for lo in 0..tile {
                fill(task * tile + lo, lo * width, payloads);
                for part in &mut *payloads {
                    let block = &mut part[lo * width..][..width];
                    for &(i, j) in &merges {
                        let value = block[j];
                        block[i].add(&value);
                    }
                }
            }
            for (part, payload) in payloads.iter().enumerate() {
                let mut rows = [P::ZERO; 192];
                groups.add_sparse_rows(payload, &mut rows, &live);
                for w in 0..P::WORDS.min(words - part * P::WORDS) {
                    let mut columns: [[u64; 64]; 3] =
                        std::array::from_fn(|half| std::array::from_fn(|i| rows[64 * half + i].word(w)));
                    columns.iter_mut().for_each(transpose64);
                    let start = 64 * (part * P::WORDS + w);
                    for (i, sum) in sums[start..][..64].iter_mut().enumerate() {
                        *sum ^= outer[task].mul_unreduced(F192::new(columns[0][i], columns[1][i], columns[2][i]));
                    }
                }
            }
        },
        |mut a, b| {
            for (x, y) in a.iter_mut().zip(b) {
                *x ^= y;
            }
            a
        },
    );
    sums.into_iter().map(F192Unreduced::reduce).collect()
}

impl Layer {
    pub(super) fn per_pack(&self, prev: &[Bits], claim: &Claim) -> Vec<[F192; PRODUCT_BITS]> {
        let point = &claim.point[SKIP + 1..];
        let mut linear = vec![F192::ZERO; self.prev_width];
        for (gate, &w) in self.gates.iter().zip(&claim.weights) {
            for &col in &gate.taps[0] {
                linear[col as usize] += w;
            }
        }
        let (cols, weights): (Vec<_>, Vec<_>) =
            linear.into_iter().enumerate().filter(|&(_, w)| w != F192::ZERO).unzip();
        let raw = weighted_bits::<Bits>(point, &weights, BLOCK_WORDS, |block, start, payloads| {
            let input = self.block(prev, block);
            for (j, &col) in cols.iter().enumerate() {
                payloads[0][start + j] = input[col];
            }
        });

        let (gates, weights): (Vec<_>, Vec<_>) = self.gates[..self.products]
            .iter()
            .zip(claim.weights.iter().copied())
            .filter(|&(_, w)| w != F192::ZERO)
            .unzip();
        let products = weighted_bits::<Part>(point, &weights, PAYLOAD_BITS / 64, |block, start, payloads| {
            let input = self.block(prev, block);
            for (j, gate) in gates.iter().enumerate() {
                let [x, y] = [1, 2].map(|k| embed(&gate.form(input, k)));
                // The linear term in products(y, x, y) is zero. Each 24-bit pair fits in 48 bits.
                let pairs = x.as_chunks::<PART>().0.iter().zip(y.as_chunks::<PART>().0);
                for (dest, (a, b)) in payloads.iter_mut().zip(pairs) {
                    let part = std::array::from_fn(|i| mul_wide(a[i].into(), b[i].into()) as u64);
                    dest[start + j] = Part::pack(&part);
                }
            }
        });

        // The fixed binary map ones * embed(z) commutes with the weighted bit sums.
        let rmfe = &self::rmfe::RMFE;
        let images = rmfe.emb.map(|e| mul_wide(e.into(), rmfe.ones.into()) as u64);
        (0..PACKS)
            .map(|q| {
                let mut coeffs = std::array::from_fn(|i| products[48 * q + i]);
                for (&value, &image) in raw[16 * q..][..16].iter().zip(&images) {
                    let mut bits = image;
                    while bits != 0 {
                        coeffs[bits.trailing_zeros() as usize] += value;
                        bits &= bits - 1;
                    }
                }
                coeffs
            })
            .collect()
    }
}
