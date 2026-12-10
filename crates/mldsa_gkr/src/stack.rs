use crate::{
    lattice::{self, Q},
    rows::Table,
    witness::Position,
};

pub const BITS: usize = 2_753_663;
pub const WORDS: usize = BITS.div_ceil(64);
pub const ROUNDING: usize = 0;
pub const RESPONSE: usize = 1;
pub const MATRIX_SAMPLING: usize = 2;
pub const CHALLENGE_SAMPLING: usize = 3;
pub const SAMPLE_INDICES: usize = 4;
pub const SPARSE_CHALLENGE: usize = 5;
pub const HINT_DECODING: usize = 6;
pub const HINT_ENDPOINTS: usize = 7;
pub const SAMPLER_OUTPUT: usize = 8;
pub const FAMILIES: [&[usize]; 3] = [&[0, 1, 2, 3, 8, 9, 10, 11], &[4, 5, 6, 7], &[12]];
pub const KECCAK_BITS: usize = 1 << 19;

pub fn constraint_tables() -> Vec<Table> {
    crate::rows::tables().split_off(2)
}

pub fn insert_side(j: usize, h: usize, side: usize) -> usize {
    let stride = 128 >> h;
    (j / stride * 2 + side) * stride + j % stride
}

pub struct Stage {
    pub output: [usize; 23],
    pub aux: [usize; 26],
}

pub struct Layout {
    pub stages: Vec<[Stage; 8]>,
    pub quotient: [usize; 26],
    pub columns: Vec<Vec<usize>>,
    pub raw: [usize; 5],
}

impl Layout {
    pub fn new(tables: &[Table]) -> Self {
        let mut sizes = vec![KECCAK_BITS];
        for _ in 0..13 * 8 {
            sizes.extend([256; 23]);
            sizes.extend([128; 26]);
        }
        sizes.extend([1024; 26]);
        for t in tables {
            sizes.extend(std::iter::repeat_n(1 << t.rho, t.columns - t.views));
        }
        sizes.extend([1 << 14, 1 << 8, 1 << 15, 1 << 9, 1 << 13]);
        let mut order: Vec<_> = (0..sizes.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(sizes[i]));
        let mut offsets = vec![0; order.len()];
        let mut base = 0;
        for i in order {
            assert_eq!(base % sizes[i], 0);
            offsets[i] = base;
            base += sizes[i];
        }
        assert_eq!(base, BITS);
        let mut next = offsets.into_iter();
        assert_eq!(next.next(), Some(0));
        let stages = (0..13)
            .map(|_| {
                std::array::from_fn(|_| Stage {
                    output: std::array::from_fn(|_| next.next().unwrap()),
                    aux: std::array::from_fn(|_| next.next().unwrap()),
                })
            })
            .collect();
        let quotient = std::array::from_fn(|_| next.next().unwrap());
        let columns = tables
            .iter()
            .map(|t| next.by_ref().take(t.columns - t.views).collect())
            .collect();
        let raw = std::array::from_fn(|_| next.next().unwrap());
        assert!(next.next().is_none());
        Self {
            stages,
            quotient,
            columns,
            raw,
        }
    }
}

pub fn butterfly(w: &Position, pi: usize, h: usize, j: usize) -> [u32; 7] {
    let lo = insert_side(j, h, 0);
    let hi = insert_side(j, h, 1);
    let stages = &w.transforms[pi];
    let (a, b) = (stages[h][lo], stages[h][hi]);
    let product = lattice::twiddle(h, j) * b;
    let t = product % Q;
    [
        a,
        b,
        stages[h + 1][lo],
        stages[h + 1][hi],
        (a + product) / Q,
        (a + t) / Q,
        i64::from(a < t),
    ]
    .map(|x| x as u32)
}

pub fn pointwise(w: &Position, f: usize, l: usize) -> [u32; 12] {
    let mut words = [0; 12];
    for j in 0..4 {
        words[j] = w.matrix[4 * l + j][f] as u32;
        words[4 + j] = w.transforms[j][8][f] as u32;
    }
    words[8] = w.transforms[12][8][f] as u32;
    words[9] = w.transforms[8 + l][8][f] as u32;
    words[10] = w.transforms[4 + l][8][f] as u32;
    words[11] = w.quotients[l][f] as u32;
    words
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PADDING_RECORD, pack::pack, padding, witness::position};

    #[test]
    fn layout_and_padding_boundaries() {
        assert_eq!(
            keccak256::hash(crate::TRANSPOSE_PAYLOAD),
            [
                0xfb, 0x11, 0xdc, 0x64, 0xb9, 0xe4, 0xf1, 0xbb, 0x49, 0xbf, 0x44, 0x28, 0x8e, 0x9f, 0xcb, 0x2a, 0xea,
                0x2d, 0x24, 0x5c, 0x79, 0xda, 0x6d, 0xba, 0x0d, 0x98, 0x07, 0x5a, 0xe3, 0x7b, 0xb2, 0xc8,
            ],
        );
        let tables = constraint_tables();
        let layout = Layout::new(&tables);
        let mut offsets = vec![0];
        for stages in &layout.stages {
            for stage in stages {
                offsets.extend(stage.output);
                offsets.extend(stage.aux);
            }
        }
        offsets.extend(layout.quotient);
        offsets.extend(layout.columns.iter().flatten());
        offsets.extend(layout.raw);
        let bytes: Vec<_> = offsets
            .into_iter()
            .flat_map(|x: usize| (x as u32).to_le_bytes())
            .collect();
        assert_eq!(
            keccak256::hash(&bytes),
            [
                253, 7, 140, 72, 146, 161, 161, 168, 243, 183, 226, 213, 226, 209, 121, 43, 221, 125, 86, 210, 249,
                186, 211, 92, 221, 115, 33, 223, 70, 94, 156, 75,
            ]
        );
        let public = padding();
        let sig = &PADDING_RECORD[crate::SIGNATURE_OFFSET..];
        let w = position(public.pk, public.message, sig).unwrap();
        let stack = pack(&layout, &tables, &w, public.pk, public.message, sig).unwrap();
        let read = |planes: &[usize], row| {
            planes
                .iter()
                .enumerate()
                .map(|(bit, base)| {
                    let o: usize = *base + row;
                    (((stack.words[o / 64] >> (o % 64)) & 1) as i64) << bit
                })
                .sum::<i64>()
        };
        for (pi, stages) in layout.stages.iter().enumerate() {
            for (h, stage) in stages.iter().enumerate() {
                let mut seen = [false; 256];
                for j in 0..128 {
                    let [a, b, ap, bp, k, ep, em] = butterfly(&w, pi, h, j).map(i64::from);
                    for (side, x) in [ap, bp].into_iter().enumerate() {
                        let c = insert_side(j, h, side);
                        assert!(!std::mem::replace(&mut seen[c], true));
                        assert_eq!((c >> (7 - h)) & 1, side);
                        assert_eq!(read(&stage.output, c), x);
                    }
                    assert_eq!(read(&stage.aux, j), k | ep << 24 | em << 25);
                    assert_eq!(lattice::twiddle(h, j) * b + a - ap, k * Q);
                    assert_eq!(2 * a - ap - bp, (ep - em) * Q);
                }
                assert!(seen.iter().all(|v| *v));
            }
        }
        for l in 0..4 {
            for f in 0..256 {
                let v = pointwise(&w, f, l).map(i64::from);
                let s = (0..4).map(|j| v[j] * v[4 + j]).sum::<i64>() - v[8] * v[9];
                assert_eq!(v[10], s.rem_euclid(Q));
                assert_eq!(read(&layout.quotient, f + 256 * l), Q + s.div_euclid(Q));
            }
        }
        assert_eq!(pointwise(&w, 0, 0)[10], 4_949_509);
    }
}
