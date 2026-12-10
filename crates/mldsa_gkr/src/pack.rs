//! Pack row assignments and Keccak states into the committed stack.
use crate::{
    lattice::{G, Q, unpack},
    rows::Table,
    sponge::permutation_slot,
    stack::{
        CHALLENGE_SAMPLING, HINT_DECODING, HINT_ENDPOINTS, Layout, MATRIX_SAMPLING, RESPONSE, ROUNDING, SAMPLE_INDICES,
        SAMPLER_OUTPUT, SPARSE_CHALLENGE, WORDS, butterfly,
    },
    witness::Position,
};

pub struct BitTable {
    pub words: Vec<u64>,
}

pub fn transpose(mut data: [u64; 64]) -> [u64; 64] {
    experimental_keccak_gkr::witness::transpose64_portable(&mut data);
    data
}

fn planes(out: &mut BitTable, bases: &[usize], first_row: usize, values: [u32; 64]) {
    for (&base, value) in bases.iter().zip(transpose(values.map(u64::from))) {
        out.words[(base + first_row) / 64] = value;
    }
}

fn pack_lattice(out: &mut BitTable, layout: &Layout, w: &Position) {
    for (pi, stages) in layout.stages.iter().enumerate() {
        for (h, stage) in stages.iter().enumerate() {
            for first in (0..256).step_by(64) {
                planes(
                    out,
                    &stage.output,
                    first,
                    std::array::from_fn(|i| w.transforms[pi][h + 1][first + i] as u32),
                );
            }
            for first in [0, 64] {
                planes(
                    out,
                    &stage.aux,
                    first,
                    std::array::from_fn(|i| {
                        let [_, _, _, _, k, ep, em] = butterfly(w, pi, h, first + i);
                        k | (ep << 24) | (em << 25)
                    }),
                );
            }
        }
    }
    for l in 0..4 {
        for first in (0..256).step_by(64) {
            planes(
                out,
                &layout.quotient,
                l * 256 + first,
                std::array::from_fn(|i| w.quotients[l][first + i] as u32),
            );
        }
    }
}

impl BitTable {
    fn write(&mut self, base: usize, bits: u64, width: usize) {
        let mask = u64::MAX >> (64 - width);
        self.words[base / 64] |= (bits & mask) << (base % 64);
    }

    fn bytes(&mut self, base: usize, data: &[u8]) {
        for (i, &v) in data.iter().enumerate() {
            self.write(base + 8 * i, v.into(), 8);
        }
    }
}

// The low-to-high fields of one native row, in the order used by row_bits.
fn ports(table: usize) -> &'static [(&'static str, usize)] {
    match table {
        ROUNDING => &[("r", 23), ("h", 1), ("t", 6), ("v", 18)],
        RESPONSE => &[("f", 18)],
        MATRIX_SAMPLING => &[("v", 23), ("ord", 9)],
        CHALLENGE_SAMPLING => &[("y", 8), ("n", 6)],
        SAMPLE_INDICES => &[("J", 8), ("s", 1), ("cj", 2)],
        SPARSE_CHALLENGE => &[("J", 8), ("s", 1), ("cj", 2), ("cur", 2), ("kb", 8), ("eqi", 1)],
        HINT_DECODING => &[("e", 32), ("sb", 8), ("nz", 1), ("y", 8), ("py", 8)],
        HINT_ENDPOINTS => &[("e", 32)],
        SAMPLER_OUTPUT => &[("v", 23)],
        _ => unreachable!(),
    }
}

fn row_bits(table: usize, row: usize, w: &Position, sig: &[u8], ord: &mut u64) -> u64 {
    let k = row % 256;
    let i = row / 256;
    match table {
        ROUNDING => {
            let r = w.transforms[4 + i][0][k] as u64;
            let adjusted = r + G as u64 - 1;
            let divisor = (2 * G) as u64;
            r | (w.hints[i][k] as u64) << 23 | (adjusted / divisor) << 24 | (adjusted % divisor) << 30
        }
        RESPONSE => unpack(&sig[32..2336], row, 18) as u64,
        MATRIX_SAMPLING => {
            let u = row % 512;
            if u == 0 {
                *ord = 0;
            }
            let value = if u < 336 {
                let b = &w.matrix_bytes[row / 512][3 * u..][..3];
                u32::from_le_bytes([b[0], b[1], b[2] & 127, 0]) as u64
            } else {
                Q as u64
            };
            let bits = value | (*ord << 23);
            *ord += u64::from(value < Q as u64);
            bits
        }
        CHALLENGE_SAMPLING => {
            let y = u64::from(w.ball_bytes.get(8 + row).copied().unwrap_or(255));
            let bits = y | (*ord << 8);
            *ord += u64::from(*ord < 39 && y <= 217 + *ord);
            bits
        }
        SAMPLE_INDICES | SPARSE_CHALLENGE => {
            let n = if table == SAMPLE_INDICES { row } else { i };
            let j = w.ranks.get(n).copied().unwrap_or(0);
            let sign = if n < 39 {
                (w.ball_bytes[n / 8] >> (n % 8)) & 1
            } else {
                0
            };
            let cells = &w.cells[n.min(39)];
            let encode = |v| u64::from(v == 1) | (u64::from(v == Q - 1) << 1);
            let selection = u64::from(j) | (u64::from(sign) << 8) | (encode(cells[j as usize]) << 9);
            if table == SAMPLE_INDICES {
                return selection;
            }
            selection | (encode(cells[k]) << 11) | ((k as u64) << 13) | (u64::from(n < 39 && k == 217 + n) << 21)
        }
        HINT_DECODING | HINT_ENDPOINTS => {
            let ends = u32::from_le_bytes(sig[2416..crate::SIGNATURE_BYTES].try_into().unwrap()) as u64;
            if table == HINT_ENDPOINTS {
                return ends;
            }
            let y = if row < 80 { sig[2336 + row] } else { 0 };
            let previous = if (1..80).contains(&row) { sig[2335 + row] } else { 0 };
            ends | ((row as u64) << 32)
                | (u64::from(row != 0) << 40)
                | (u64::from(y) << 41)
                | (u64::from(previous) << 49)
        }
        SAMPLER_OUTPUT => w.matrix[i][k] as u64,
        _ => unreachable!(),
    }
}

pub fn pack(
    layout: &Layout,
    tables: &[Table],
    w: &Position,
    pk: &[u8],
    msg: &[u8],
    sig: &[u8],
) -> Result<BitTable, &'static str> {
    let mut out = BitTable { words: vec![0; WORDS] };
    let mut mu = [0; 40];
    mu[2..34].copy_from_slice(msg);
    for (base, data) in layout.raw.into_iter().zip([pk, msg, sig, &mu, &w.digits]) {
        out.bytes(base, data);
    }
    for t in 0..128 {
        for l in 0..25 {
            out.words[t + 128 * l] = w.permutations.inputs[t][l];
        }
    }
    let ends = (0..16)
        .map(|s| 8 * s + 5)
        .chain([9, 10, 17, 19, 30, 31].map(permutation_slot));
    for (e, t) in ends.enumerate() {
        for l in 0..25 {
            let slot = 25 * e + l;
            out.words[slot / 14 + 128 * (50 + slot % 14)] = w.permutations.outputs[t][l];
        }
    }
    for (instance, bases) in layout.columns.iter().enumerate() {
        let t = &tables[instance];
        let mut ord = 0;
        let columns: Vec<_> = ports(instance)
            .iter()
            .flat_map(|&(name, width)| t.ports[name][..width].iter().map(|f| f.columns[0]))
            .collect();
        let mut values = vec![0; t.columns + t.public];
        let rows = 1usize << t.rho;
        let width = rows.min(64);
        for start in (0..rows).step_by(64) {
            values.fill(0);
            let mut packed = [0; 64];
            for (lane, bits) in packed[..width].iter_mut().enumerate() {
                *bits = row_bits(instance, start + lane, w, sig, &mut ord);
            }
            for (&col, plane) in columns.iter().zip(transpose(packed)) {
                values[col] |= plane;
            }
            t.complete(&mut values, u64::MAX >> (64 - width))?;
            for (col, &base) in bases.iter().enumerate() {
                out.write(base + start, values[t.views + col], width);
            }
        }
    }
    pack_lattice(&mut out, layout, w);
    Ok(out)
}
