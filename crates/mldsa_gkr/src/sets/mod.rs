//! Native witnesses for the two four-bit high-digit parameter sets.
pub mod boundary;
pub mod pack;
pub mod witness;

use crate::sponge::{State, permutation_slot};
use keccak256::keccak_f;
use primitives::field::F64;
use witness::Position;

pub type Result<T> = std::result::Result<T, &'static str>;
pub const GAMMA1: i64 = 1 << 19;
pub const GAMMA2: i64 = (crate::lattice::Q - 1) / 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Set {
    Dsa65,
    Dsa87,
}

pub struct Params {
    pub k: usize,
    pub l: usize,
    pub tau: usize,
    pub beta: i64,
    pub hint_limit: usize,
    pub prefix: usize,
    pub slots: usize,
    pub bits: usize,
    pub stem: &'static [u8; 6],
    padding: &'static str,
}

#[derive(Clone, Copy)]
pub struct Input<'a> {
    params: &'static Params,
    pk: &'a [u8],
    message: &'a [u8; 32],
    sig: &'a [u8],
}

impl Set {
    pub fn params(self) -> &'static Params {
        match self {
            Self::Dsa65 => &Params {
                k: 6,
                l: 5,
                tau: 49,
                beta: 196,
                hint_limit: 55,
                prefix: 48,
                slots: 256,
                bits: 4_554_908,
                stem: b"dsa65/",
                padding: include_str!("../../tables/65/padding.hex"),
            },
            Self::Dsa87 => &Params {
                k: 8,
                l: 7,
                tau: 60,
                beta: 120,
                hint_limit: 75,
                prefix: 64,
                slots: 512,
                bits: 7_349_437,
                stem: b"dsa87/",
                padding: include_str!("../../tables/87/padding.hex"),
            },
        }
    }

    pub fn input<'a>(self, pk: &'a [u8], message: &'a [u8], sig: &'a [u8]) -> Result<Input<'a>> {
        let params = self.params();
        if pk.len() != 32 + 320 * params.k || sig.len() != params.hint_offset() + params.hint_limit + params.k {
            return Err("input length");
        }
        let message = message.try_into().map_err(|_| "message length")?;
        Ok(Input {
            params,
            pk,
            message,
            sig,
        })
    }

    pub fn signed(self, bytes: &[u8]) -> Result<Input<'_>> {
        let (pk, tail) = bytes.split_at_checked(32 + 320 * self.params().k).ok_or("short key")?;
        let (message, sig) = tail.split_at_checked(32).ok_or("short message")?;
        self.input(pk, message, sig)
    }

    pub fn padding(self) -> Vec<u8> {
        let text = self.params().padding.trim_end();
        assert_eq!(text.len() % 2, 0);
        (0..text.len())
            .step_by(2)
            .map(|i| u8::from_str_radix(&text[i..i + 2], 16).unwrap())
            .collect()
    }
}

impl Params {
    pub fn hint_offset(&self) -> usize {
        self.prefix + 640 * self.l
    }
}

pub struct Permutations {
    pub inputs: Vec<State>,
    pub outputs: Vec<State>,
    pub ends: Vec<usize>,
    next: usize,
}

impl Permutations {
    fn new(slots: usize) -> Self {
        let mut zero_output = [0; 25];
        keccak_f(&mut zero_output);
        Self {
            inputs: vec![[0; 25]; slots],
            outputs: vec![zero_output; slots],
            ends: Vec::new(),
            next: 0,
        }
    }

    fn sponge(&mut self, stream: Option<usize>, data: &[u8], suffix: u8, squeeze: usize) -> Vec<u8> {
        let rate = if stream.is_some() { 168 } else { 136 };
        let blocks = 1 + data.len() / rate;
        let mut padded = data.to_vec();
        padded.resize(blocks * rate, 0);
        padded[data.len()] = suffix;
        *padded.last_mut().unwrap() |= 128;
        let mut state = [0; 25];
        let mut result = Vec::with_capacity(rate * squeeze);
        for i in 0..blocks + squeeze - 1 {
            let slot = match stream {
                Some(s) => 8 * s + i,
                None => {
                    self.next += 1;
                    permutation_slot(self.next - 1)
                }
            };
            if i < blocks {
                for (lane, word) in padded[i * rate..][..rate].as_chunks::<8>().0.iter().enumerate() {
                    state[lane] ^= u64::from_le_bytes(*word);
                }
            }
            self.inputs[slot] = state;
            keccak_f(&mut state);
            self.outputs[slot] = state;
            if i + 1 >= blocks {
                result.extend(state[..rate / 8].iter().flat_map(|x| x.to_le_bytes()));
            }
            if i + 2 == blocks + squeeze {
                self.ends.push(slot);
            }
        }
        result
    }

    fn hash(&mut self, data: &[u8]) -> [u8; 32] {
        self.sponge(None, data, 1, 1)[..32].try_into().unwrap()
    }
}

pub struct Batch {
    pub n: usize,
    pub digest: [u8; 32],
    pub positions: Vec<Position>,
    pub stack: Vec<F64>,
    pub layout: pack::Layout,
    pub keccak: keccak_gkr::Witness,
}

pub fn shape(n: usize) -> Result<(usize, usize)> {
    if !(1..=1 << 23).contains(&n) {
        return Err("batch count");
    }
    let p = n.next_power_of_two().max(16);
    let words = (1usize << 17).checked_mul(p).ok_or("stack size")?;
    std::alloc::Layout::array::<F64>(words).map_err(|_| "stack size")?;
    Ok((p, words))
}

pub fn build(set: Set, records: &[Input<'_>]) -> Result<Batch> {
    let n = records.len();
    let (p, words) = shape(n)?;
    let params = set.params();
    if records.iter().any(|r| r.params.k != params.k) {
        return Err("parameter set");
    }
    let slots = params.slots.checked_mul(p).ok_or("slot count")?;
    let mut stack = Vec::new();
    stack.try_reserve_exact(words).map_err(|_| "stack allocation")?;
    let mut positions = Vec::new();
    positions.try_reserve_exact(p).map_err(|_| "position allocation")?;
    let mut inputs = Vec::new();
    inputs.try_reserve_exact(slots).map_err(|_| "slot allocation")?;
    let mut heap = Vec::new();
    heap.try_reserve_exact(2 * p).map_err(|_| "tree allocation")?;
    heap.resize(p, [0; 32]);
    let bytes = set.padding();
    let padding = set.signed(&bytes)?;
    let get = |i| records.get(i).copied().unwrap_or(padding);
    let leaves = parallel::map_collect(p, |i| {
        let r = get(i);
        let mut w = witness::position(r)?;
        let label = if i < n { b"leaf/r" } else { b"leaf/p" };
        let data = [
            params.stem.as_slice(),
            label,
            &(i as u32).to_le_bytes(),
            r.pk,
            r.message,
            &r.sig[..params.prefix],
        ]
        .concat();
        let leaf = w.permutations.hash(&data);
        Ok((w, leaf))
    });
    for result in leaves {
        let (w, leaf) = result?;
        heap.push(leaf);
        positions.push(w);
    }
    for i in (0..p).rev() {
        let data = if i == 0 {
            [
                params.stem.as_slice(),
                b"stmt/v1\0\0\0",
                &(n as u32).to_le_bytes(),
                &p.ilog2().to_le_bytes(),
                &1u32.to_le_bytes(),
                &[0; 4],
                &heap[1],
            ]
            .concat()
        } else {
            [params.stem.as_slice(), b"node/v1\0\0\0", &heap[2 * i], &heap[2 * i + 1]].concat()
        };
        heap[i] = positions[i].permutations.hash(&data);
    }
    stack.resize(words, F64::ZERO);
    let layout = pack::Layout::new(set);
    let packed = parallel::map_collect(p, |i| layout.pack(&positions[i], get(i)))
        .into_iter()
        .collect::<Result<Vec<_>>>()?;
    // Transpose a tile at a time, leaving the Keccak prefix to the generator.
    let start = 50 * params.slots;
    let end = params.bits.div_ceil(64);
    parallel::chunks_mut(&mut stack[start * p..end * p], 32 * p, |tile, dst| {
        let first = start + 32 * tile;
        for (i, words) in packed.iter().enumerate() {
            for (row, &word) in dst.chunks_exact_mut(p).zip(&words[first..]) {
                row[i] = F64(word);
            }
        }
    });
    drop(packed);
    inputs.resize(slots, [0; 25]);
    parallel::fill(&mut inputs, |i| positions[i % p].permutations.inputs[i / p]);
    let shape = keccak_gkr::Shape::new(slots, 12);
    // SAFETY: the generator writes valid field words into the initialized prefix.
    let states = unsafe { primitives::as_uninit_mut(&mut stack[..50 * slots]) };
    let keccak = keccak_gkr::Witness::generate(shape, &inputs, states);
    Ok(Batch {
        n,
        digest: heap[0],
        positions,
        stack,
        layout,
        keccak,
    })
}
