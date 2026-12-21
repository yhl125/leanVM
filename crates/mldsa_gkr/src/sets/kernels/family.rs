use crate::common::stack_bit;
use crate::pack::transpose;
use crate::sets::{Batch, Set};
use crate::stack::{SAMPLER_OUTPUT, insert_side};

pub const LOGS: [usize; 4] = [14, 13, 10, 11];
pub const BLOCK: usize = keccak_gkr::witness::BLOCK;
pub type Bits = [u64; BLOCK / 64];
type Forms = [&'static [u16]; 3];
type Taps = &'static [&'static [Forms]];

struct Direction {
    order: &'static [u32; 255],
    slots: &'static [u8; 1024],
    columns: &'static [([u64; 4], &'static [[u16; 2]])],
}

macro_rules! graphs {
    ($name:ident, $source:literal) => {
        mod $name {
            use super::*;
            include!($source);
            pub(super) fn graph(id: usize) -> Family {
                let (widths, layers, selection) = match id {
                    0..=2 => (BUTTERFLY_WORDS, BUTTERFLY_TAPS, Some((&FORWARD, FIXED))),
                    3 => (POINTWISE_WORDS, POINTWISE_TAPS, None),
                    _ => unreachable!(),
                };
                Family {
                    id,
                    widths,
                    layers,
                    selection,
                }
            }
        }
    };
}
graphs!(small, "../../../generated/65/gates.rs");
graphs!(large, "../../../generated/87/gates.rs");

pub struct Family {
    id: usize,
    widths: &'static [usize],
    layers: Taps,
    selection: Option<(&'static Direction, &'static [[u16; 2]])>,
}

impl Family {
    pub fn new(set: Set, id: usize) -> Self {
        match set {
            Set::Dsa65 => small::graph(id),
            Set::Dsa87 => large::graph(id),
        }
    }

    // The initial transform operands come from the witness. Read all stored
    // stages, auxiliary bits, matrix entries and shifted quotients from the stack.
    fn words(&self, b: &Batch, index: usize) -> [u32; 18] {
        let size = b.positions.len();
        let (row, pos) = (index / size, index % size);
        let w = &b.positions[pos];
        let p = w.params;
        let planes = &b.layout.planes;
        let read = |bases: &[usize], i: usize| {
            bases.iter().rev().fold(0, |v, &o| {
                (v << 1) | stack_bit(&b.stack, size, pos, o + i) as u32
            })
        };
        let mut words = [0; 18];
        if self.id < 3 {
            if let Some(pi) = p.member(self.id, row / 1024) {
                let (h, j) = (row / 128 % 8, row % 128);
                let stages = &planes.stages[pi];
                for side in 0..2 {
                    let i = insert_side(j, h, side);
                    words[side] = if h == 0 {
                        w.transforms[pi][0][i] as u32
                    } else {
                        read(&stages[h - 1].output, i)
                    };
                    words[2 + side] = read(&stages[h].output, i);
                }
                let aux = read(&stages[h].aux, j);
                words[4..7].copy_from_slice(&[aux & 0xffffff, (aux >> 24) & 1, aux >> 25]);
            }
        } else {
            let (i, f) = (row / 256, row % 256);
            let final_word = |pi: usize| read(&planes.stages[pi][7].output, f);
            if i < p.k {
                for j in 0..p.l {
                    words[j] = read(&planes.columns[SAMPLER_OUTPUT], (i * p.l + j) * 256 + f);
                    words[p.l + j] = final_word(j);
                }
                words[2 * p.l..2 * p.l + 3]
                    .copy_from_slice(&[p.l + 2 * p.k, p.l + p.k + i, p.l + i].map(final_word));
            }
            words[2 * p.l + 3] = read(&planes.quotient, row);
        }
        words
    }

    pub fn inputs(&self, b: &Batch, first: usize, len: usize) -> Vec<Bits> {
        let n = b.positions.len();
        assert!((1..=BLOCK).contains(&len) && first <= (n << LOGS[self.id]) - len);
        if self.id == 3 {
            assert_eq!(self.widths.len(), 2 * b.positions[0].params.l + 4);
        }
        self.pack_inputs(len, |j| self.words(b, first + j))
    }

    // The native prover still has the integers from which the stack was packed.
    pub(crate) fn witness_inputs(&self, b: &Batch, first: usize) -> Vec<Bits> {
        let n = b.positions.len();
        self.pack_inputs(BLOCK, |j| {
            let w = &b.positions[(first + j) % n];
            let row = (first + j) / n;
            let mut words = [0; 18];
            if self.id == 3 {
                w.pointwise(row, &mut words[..self.widths.len()]);
            } else {
                words[..7].copy_from_slice(&w.forward_row(self.id, row));
            }
            words
        })
    }

    fn pack_inputs(&self, len: usize, input: impl Fn(usize) -> [u32; 18]) -> Vec<Bits> {
        let mut dest = vec![[0; BLOCK / 64]; 1 + self.widths.iter().sum::<usize>()];
        for base in (0..len).step_by(64) {
            let used = (len - base).min(64);
            let mut lanes = [[0; 18]; 64];
            for (j, lane) in lanes[..used].iter_mut().enumerate() {
                *lane = input(base + j);
            }
            dest[0][base / 64] = u64::MAX >> (64 - used);
            let mut col = 1;
            for (pair, widths) in self.widths.chunks(2).enumerate() {
                let width = widths.iter().sum::<usize>();
                let bits =
                    transpose(lanes.map(|v| {
                        u64::from(v[2 * pair]) | (u64::from(v[2 * pair + 1]) << widths[0])
                    }));
                for &word in &bits[..width] {
                    dest[col][base / 64] = word;
                    col += 1;
                }
            }
        }
        dest
    }

    // Position is the fast coordinate. Select within a word even when a
    // partial block starts partway through a slot, including dummy members.
    pub fn layers(
        &self,
        n: usize,
        first: usize,
        mut prev: Vec<Bits>,
        mut emit: impl FnMut(usize, &[Bits]),
    ) {
        emit(0, &prev);
        for (depth, gates) in self.layers.iter().enumerate() {
            let mut next = vec![[0; BLOCK / 64]; gates.len()];
            if let Some((direction, fixed)) = self.selection.filter(|_| depth == 3) {
                for &[out, src] in fixed {
                    for (dst, v) in next[out as usize].iter_mut().zip(prev[src as usize]) {
                        *dst ^= v;
                    }
                }
                for &(mask, pairs) in direction.columns {
                    for word in 0..BLOCK / 64 {
                        let mut chosen = 0;
                        let mut j = 0;
                        while j < 64 {
                            let index = first + 64 * word + j;
                            let slot = direction.slots[(index / n) % 1024] as usize;
                            let count = (n - index % n).min(64 - j);
                            if mask[slot / 64] >> (slot % 64) & 1 != 0 {
                                chosen |= (u64::MAX >> (64 - count)) << j;
                            }
                            j += count;
                        }
                        if chosen != 0 {
                            for &[out, src] in pairs {
                                next[out as usize][word] ^= prev[src as usize][word] & chosen;
                            }
                        }
                    }
                }
            } else {
                let form = |taps: &[u16]| {
                    let mut bits = [0; BLOCK / 64];
                    for &i in taps {
                        for (a, b) in bits.iter_mut().zip(prev[i as usize]) {
                            *a ^= b;
                        }
                    }
                    bits
                };
                for (out, &[z, x, y]) in next.iter_mut().zip(*gates) {
                    *out = form(z);
                    if !x.is_empty() {
                        let (a, b) = (form(x), form(y));
                        for i in 0..BLOCK / 64 {
                            out[i] ^= a[i] & b[i];
                        }
                    }
                }
            }
            emit(depth + 1, &next);
            prev = next;
        }
    }
}

#[test]
fn witness_integers_match_stack_planes() {
    for set in [Set::Dsa65, Set::Dsa87] {
        let bytes = set.padding();
        let b = crate::sets::build(set, &[set.signed(&bytes).unwrap()]).unwrap();
        for (id, log) in LOGS.into_iter().enumerate() {
            let f = Family::new(set, id);
            for first in (0..b.positions.len() << log).step_by(BLOCK) {
                assert_eq!(f.witness_inputs(&b, first), f.inputs(&b, first, BLOCK));
            }
        }
    }
}
