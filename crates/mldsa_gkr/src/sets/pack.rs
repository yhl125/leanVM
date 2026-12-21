use super::{
    GAMMA1, GAMMA2, Input, Params, Result, Set,
    witness::{Position, candidate},
};
use crate::lattice::{Q, unpack};
use crate::pack::transpose;
use crate::stack::{
    self, CHALLENGE_SAMPLING, HINT_DECODING, HINT_ENDPOINTS, MATRIX_SAMPLING, RESPONSE, ROUNDING, SAMPLE_INDICES,
    SAMPLER_OUTPUT, SPARSE_CHALLENGE, Stage,
};

// Reader is private in the fixed-set module. Keep a single source for the binary format.
pub mod rows {
    include!("../rows.rs");

    pub(super) fn load(set: super::Set) -> Vec<Table> {
        let (bytes, log): (&[u8], _) = match set {
            super::Set::Dsa65 => (include_bytes!("../../generated/65/templates.bin"), 14),
            super::Set::Dsa87 => (include_bytes!("../../generated/87/templates.bin"), 15),
        };
        let mut reader = Reader(bytes);
        for _ in 0..2 {
            reader.table(10);
        }
        let tables = [11, 11, log, 9, 6, 14, 7, 0, log - 1].map(|rho| reader.table(rho));
        assert!(reader.0.is_empty());
        tables.into()
    }
}

pub struct Layout {
    pub tables: Vec<rows::Table>,
    pub planes: stack::Layout,
    params: &'static Params,
}

impl Layout {
    pub fn new(set: Set) -> Self {
        let params = set.params();
        let tables = rows::load(set);
        let count = params.l + 2 * params.k + 1;
        let mut sizes = vec![params.slots * 4096];
        for _ in 0..8 * count {
            sizes.extend([256; 23]);
            sizes.extend([128; 26]);
        }
        sizes.extend([2048; 26]);
        for t in &tables {
            sizes.extend(std::iter::repeat_n(1 << t.rho, t.columns - t.views));
        }
        sizes.extend([64 * params.slots, 256, 128 * params.slots, 512, 8192]);
        let mut order: Vec<_> = (0..sizes.len()).collect();
        order.sort_by_key(|&i| std::cmp::Reverse(sizes[i]));
        let mut offsets = vec![0; order.len()];
        let mut end = 0;
        for i in order {
            offsets[i] = end;
            end += sizes[i];
        }
        assert_eq!(end, params.bits);
        let mut next = offsets.into_iter();
        assert_eq!(next.next(), Some(0));
        let stages = (0..count)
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
            tables,
            planes: stack::Layout {
                stages,
                quotient,
                columns,
                raw,
            },
            params,
        }
    }

    // Keccak input and intermediate lanes are generated over the transposed batch.
    pub(crate) fn pack(&self, w: &Position, r: Input<'_>) -> Result<Vec<u64>> {
        let p = self.params;
        assert_eq!((w.params.k, r.params.k), (p.k, p.k));
        let mut out = vec![0; p.bits.div_ceil(64)];
        let mut mu = [0; 40];
        mu[2..34].copy_from_slice(r.message);
        for (base, bytes) in self
            .planes
            .raw
            .into_iter()
            .zip([r.pk, r.message, r.sig, &mu, &w.digits])
        {
            for (i, &b) in bytes.iter().enumerate() {
                out[base / 64 + i / 8] |= u64::from(b) << (8 * (i % 8));
            }
        }
        for (e, &slot) in w.permutations.ends.iter().enumerate() {
            for (lane, &v) in w.permutations.outputs[slot].iter().enumerate() {
                let j = 25 * e + lane;
                out[p.slots * (50 + j % 14) + j / 14] = v;
            }
        }
        for (id, t) in self.tables.iter().enumerate() {
            let fields: &[(&str, usize)] = match id {
                ROUNDING => &[("r", 23), ("h", 1), ("t", 5), ("v", 19)],
                RESPONSE => &[("f", 20)],
                MATRIX_SAMPLING => &[("v", 23), ("ord", 9)],
                CHALLENGE_SAMPLING => &[("y", 8), ("n", 6)],
                SAMPLE_INDICES => &[("J", 8), ("s", 1), ("cj", 2)],
                SPARSE_CHALLENGE => &[("J", 8), ("s", 1), ("cj", 2), ("cur", 2), ("kb", 8), ("eqi", 1)],
                HINT_DECODING => &[("e", 8 * p.k), ("sb", 8), ("nz", 1), ("y", 8), ("py", 8)],
                HINT_ENDPOINTS => &[("e", 8 * p.k)],
                SAMPLER_OUTPUT => &[("v", 23)],
                _ => unreachable!(),
            };
            let mut cols = Vec::new();
            for &(name, width) in fields {
                let forms = &t.ports[name];
                assert_eq!(forms.len(), width);
                for f in forms {
                    assert!(!f.bit && f.columns.len() == 1);
                    cols.push(f.columns[0]);
                }
            }
            assert_eq!(cols.len() + t.gates.len(), t.columns + t.public);
            let mut values = vec![0; t.columns + t.public];
            let mut ord = 0;
            let rows = 1 << t.rho;
            let width = rows.min(64);
            let mask = u64::MAX >> (64 - width);
            for start in (0..rows).step_by(64) {
                let mut packets = [0; 64];
                for (j, packet) in packets[..width].iter_mut().enumerate() {
                    *packet = row_bits(id, start + j, w, r.sig, &mut ord);
                }
                scatter(&packets, &cols, &mut values);
                t.complete(&mut values, mask)?;
                for (c, &base) in self.planes.columns[id].iter().enumerate() {
                    out[(base + start) / 64] |= (values[t.views + c] & mask) << (base % 64);
                }
            }
        }
        let mut planes = |bases: &[usize], start, values| {
            let bits = transpose(values);
            for (b, &base) in bases.iter().enumerate() {
                out[(base + start) / 64] = bits[b];
            }
        };
        for (pi, stages) in self.planes.stages.iter().enumerate() {
            for (h, stage) in stages.iter().enumerate() {
                for first in (0..256).step_by(64) {
                    planes(
                        &stage.output,
                        first,
                        std::array::from_fn(|j| w.transforms[pi][h + 1][first + j] as u64),
                    );
                }
                for first in [0, 64] {
                    planes(
                        &stage.aux,
                        first,
                        std::array::from_fn(|j| {
                            let [_, _, _, _, q, ep, em] = w.butterfly(pi, h, first + j);
                            u64::from(q | ep << 24 | em << 25)
                        }),
                    );
                }
            }
        }
        for i in 0..8 {
            for first in (0..256).step_by(64) {
                planes(
                    &self.planes.quotient,
                    256 * i + first,
                    std::array::from_fn(|j| {
                        if i < p.k {
                            w.quotients[i][first + j] as u64
                        } else {
                            Q as u64
                        }
                    }),
                );
            }
        }
        Ok(out)
    }
}

pub fn scatter(packets: &[u128; 64], columns: &[usize], values: &mut [u64]) {
    assert!(columns.len() <= 128);
    for (limb, dest) in columns.chunks(64).enumerate() {
        let planes = transpose(packets.map(|x| (x >> (64 * limb)) as u64));
        for (bit, &col) in dest.iter().enumerate() {
            values[col] = planes[bit];
        }
    }
}

pub fn row_bits(id: usize, row: usize, w: &Position, sig: &[u8], ord: &mut u64) -> u128 {
    let p = w.params;
    let (i, k) = (row / 256, row % 256);
    let bits = match id {
        ROUNDING => {
            let (r, h) = if i < p.k {
                (w.transforms[p.l + i][0][k], w.hints[i][k])
            } else {
                (0, 0)
            };
            let a = r + GAMMA2 - 1;
            (r | h << 23 | (a / (2 * GAMMA2)) << 24 | (a % (2 * GAMMA2)) << 29) as u64
        }
        RESPONSE => {
            if i < p.l {
                unpack(&sig[p.prefix..], row, 20) as u64
            } else {
                GAMMA1 as u64
            }
        }
        MATRIX_SAMPLING => {
            let u = row % 512;
            if u == 0 {
                *ord = 0;
            }
            let v = if row / 512 < p.k * p.l && u < 336 {
                candidate(&w.matrix_bytes[row / 512][3 * u..])
            } else {
                Q
            };
            let bits = v as u64 | *ord << 23;
            *ord += u64::from(v < Q);
            bits
        }
        CHALLENGE_SAMPLING => {
            let y = u64::from(w.ball_bytes.get(8 + row).copied().unwrap_or(255));
            let bits = y | *ord << 8;
            *ord += u64::from(*ord < p.tau as u64 && y <= (256 - p.tau) as u64 + *ord);
            bits
        }
        SAMPLE_INDICES | SPARSE_CHALLENGE => {
            let n = if id == SAMPLE_INDICES { row } else { i };
            let j = w.ranks.get(n).copied().unwrap_or(0);
            let sign = if n < p.tau {
                w.ball_bytes[n / 8] >> (n % 8) & 1
            } else {
                0
            };
            let cells = &w.cells[n.min(p.tau)];
            let encode = |x| u64::from(x == 1) | u64::from(x == Q - 1) << 1;
            let sel = u64::from(j) | u64::from(sign) << 8 | encode(cells[j as usize]) << 9;
            if id == SAMPLE_INDICES {
                sel
            } else {
                sel | encode(cells[k]) << 11 | (k as u64) << 13 | u64::from(n < p.tau && k == 256 - p.tau + n) << 21
            }
        }
        HINT_DECODING | HINT_ENDPOINTS => {
            let (indices, ends) = sig[p.hint_offset()..].split_at(p.hint_limit);
            let mut e = [0; 8];
            e[..p.k].copy_from_slice(ends);
            let endpoints = u128::from(u64::from_le_bytes(e));
            if id == HINT_ENDPOINTS {
                return endpoints;
            }
            let y = indices.get(row).copied().unwrap_or(0);
            let py = if (1..p.hint_limit).contains(&row) {
                indices[row - 1]
            } else {
                0
            };
            let tail = row as u128 | u128::from(row != 0) << 8 | u128::from(y) << 9 | u128::from(py) << 17;
            return endpoints | tail << (8 * p.k);
        }
        SAMPLER_OUTPUT => {
            if i < p.k * p.l {
                w.matrix[i][k] as u64
            } else {
                0
            }
        }
        _ => unreachable!(),
    };
    u128::from(bits)
}
