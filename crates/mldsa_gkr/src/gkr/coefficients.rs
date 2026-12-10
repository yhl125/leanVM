use super::layer_support::SparseGroups;
use super::{
    BLOCK_WORDS, Bits, Claim, F128, F128Unreduced, Layer, PACKS, PART, PART_WORDS, PAYLOAD_BITS, PRODUCT_BITS, Part,
    SKIP, embed, eq_table, mul_wide, parallel, products, rmfe, transpose64,
};

// Contract Boolean payload columns with the factored block and gate weights.
fn weighted_bits(
    point: &[F128],
    weights: &[F128],
    words: usize,
    fill: impl Fn(usize, usize, &mut [Vec<Part>]) + Sync,
) -> Vec<F128> {
    let width = weights.len();
    if width == 0 {
        return vec![F128::ZERO; 64 * words];
    }
    let blocks = 1usize << point.len();
    let tile = (2048 / width)
        .clamp(1, 32)
        .min((blocks / parallel::num_threads()).max(1));
    let (low, high) = point.split_at(tile.ilog2() as usize);
    let tile = 1 << low.len();
    let outer = eq_table(high);
    let inner: Vec<_> = eq_table(low)
        .into_iter()
        .flat_map(|w| weights.iter().map(move |&a| w * a))
        .collect();
    let groups = SparseGroups::new(&inner);
    let live = groups.live_buckets();
    let sums = parallel::map_reduce_with_state(
        outer.len(),
        || vec![vec![Part::ZERO; inner.len()]; words.div_ceil(PART_WORDS)],
        || vec![F128Unreduced::ZERO; 64 * words],
        |payloads, sums, task| {
            for lo in 0..tile {
                fill(task * tile + lo, lo * width, payloads);
            }
            for (part, payload) in payloads.iter().enumerate() {
                let mut rows = [Part::ZERO; 128];
                groups.add_sparse_rows(payload, &mut rows, &live);
                for w in 0..PART_WORDS.min(words - part * PART_WORDS) {
                    let mut columns: [[u64; 64]; 2] =
                        std::array::from_fn(|half| std::array::from_fn(|i| rows[64 * half + i].0[w]));
                    columns.iter_mut().for_each(transpose64);
                    let start = 64 * (part * PART_WORDS + w);
                    for (i, sum) in sums[start..][..64].iter_mut().enumerate() {
                        *sum ^= outer[task].mul_unreduced(F128::new(columns[0][i], columns[1][i]));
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
    sums.into_iter().map(F128Unreduced::reduce).collect()
}

impl Layer {
    pub(super) fn per_pack(&self, prev: &[Bits], claim: &Claim) -> Vec<[F128; PRODUCT_BITS]> {
        let point = &claim.point[SKIP + 1..];
        let mut linear = vec![F128::ZERO; self.prev_width];
        for (gate, &w) in self.gates.iter().zip(&claim.weights) {
            for &col in &gate.taps[0] {
                linear[col as usize] += w;
            }
        }
        let (cols, weights): (Vec<_>, Vec<_>) =
            linear.into_iter().enumerate().filter(|&(_, w)| w != F128::ZERO).unzip();
        let raw = weighted_bits(point, &weights, BLOCK_WORDS, |block, start, payloads| {
            let input = self.block(prev, block);
            for (j, &col) in cols.iter().enumerate() {
                for (part, words) in input[col].chunks(PART_WORDS).enumerate() {
                    payloads[part][start + j].0[..words.len()].copy_from_slice(words);
                }
            }
        });

        let (gates, weights): (Vec<_>, Vec<_>) = self.gates[..self.products]
            .iter()
            .zip(claim.weights.iter().copied())
            .filter(|&(_, w)| w != F128::ZERO)
            .unzip();
        let products = weighted_bits(point, &weights, PAYLOAD_BITS / 64, |block, start, payloads| {
            let input = self.block(prev, block);
            for (j, gate) in gates.iter().enumerate() {
                let [x, y] = [1, 2].map(|k| embed(&gate.form(input, k)));
                let p = products(&y, &x, &y);
                for (dest, part) in payloads.iter_mut().zip(p.as_chunks::<PART>().0) {
                    dest[start + j] = Part::pack(part);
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
