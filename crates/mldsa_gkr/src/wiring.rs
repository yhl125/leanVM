use crate::boundary::Boundary;
use crate::parallel;
use crate::row::Opening;
use crate::stack::{
    CHALLENGE_SAMPLING, HINT_DECODING, HINT_ENDPOINTS, Layout, MATRIX_SAMPLING, RESPONSE, ROUNDING, SAMPLE_INDICES,
    SPARSE_CHALLENGE,
};
use crate::{rows::Table, sponge::permutation_slot};
use stable_primitives::field::F128;
use stable_primitives::field::powers;
use stable_primitives::multilinear::eq_table_serial;
use std::collections::HashMap;

pub const DIMS: [usize; 19] = [15, 15, 15, 15, 13, 20, 19, 13, 18, 17, 12, 12, 6, 15, 11, 5, 9, 10, 2];
const SIZE: usize = 1 << 22;

pub trait Coefficients {
    fn empty() -> Self;
    fn fast() -> bool {
        false
    }
    fn openings(opens: &[Opening], scales: &[F128], rhs: &mut F128) -> Self
    where
        Self: Sized,
    {
        direct_openings(opens, scales, rhs)
    }
    // Writable span starting at an absolute bit offset, at least to its word boundary.
    fn span(&mut self, at: usize) -> &mut [F128];
    fn words(&self) -> impl Iterator<Item = (usize, &[F128])>;

    fn add_open(&mut self, mut at: usize, mut eq: &[F128], scale: F128) {
        while !eq.is_empty() {
            let dst = self.span(at);
            let n = dst.len().min(eq.len());
            for (x, &v) in dst.iter_mut().zip(&eq[..n]) {
                *x += scale * v;
            }
            at += n;
            eq = &eq[n..];
        }
    }
}

pub(super) fn direct_openings<C: Coefficients>(opens: &[Opening], scales: &[F128], rhs: &mut F128) -> C {
    let mut table = C::empty();
    let mut points = HashMap::new();
    for (o, &w) in opens.iter().zip(scales) {
        let key: Vec<_> = o.x.iter().map(|e| e.to_limbs()).collect();
        let eq = points.entry(key).or_insert_with(|| eq_table_serial(&o.x));
        *rhs += w * o.value;
        table.add_open(o.base, eq, w);
    }
    table
}

#[cfg(test)]
impl Coefficients for Vec<F128> {
    fn words(&self) -> impl Iterator<Item = (usize, &[F128])> {
        self.chunks_exact(64).enumerate()
    }

    fn empty() -> Self {
        vec![F128::ZERO; SIZE]
    }
    fn span(&mut self, at: usize) -> &mut [F128] {
        &mut self[at..]
    }
}

// Only word blocks addressed by a family or an OPEN are allocated.
pub struct Sparse {
    slots: Vec<usize>,
    pub ids: Vec<usize>,
    pub values: Vec<F128>,
}

impl Coefficients for Sparse {
    fn words(&self) -> impl Iterator<Item = (usize, &[F128])> {
        self.ids.iter().copied().zip(self.values.chunks_exact(64))
    }

    fn fast() -> bool {
        true
    }
    fn openings(opens: &[Opening], scales: &[F128], rhs: &mut F128) -> Self {
        // Bucket overlapping OPEN spans by destination. Each worker owns whole words.
        const BITS: usize = 4096;
        let mut buckets = vec![Vec::new(); SIZE / BITS];
        let mut points = HashMap::new();
        let mut eqs = Vec::new();
        let mut last_word = 0;
        for (o, &scale) in opens.iter().zip(scales) {
            *rhs += scale * o.value;
            let id = *points.entry(&o.x).or_insert_with(|| {
                eqs.push(eq_table_serial(&o.x));
                eqs.len() - 1
            });
            let end = o.base + eqs[id].len();
            last_word = last_word.max(end.div_ceil(64));
            for bucket in o.base / BITS..end.div_ceil(BITS) {
                buckets[bucket].push((o.base, id, scale));
            }
        }
        let used: Vec<_> = (0..buckets.len()).filter(|&i| !buckets[i].is_empty()).collect();
        let mut values = parallel::map_collect(used.len() * BITS, |_| F128::ZERO);
        parallel::chunks_mut(&mut values, BITS, |chunk, dst| {
            let bucket = used[chunk];
            let begin = bucket * BITS;
            for &(base, id, w) in &buckets[bucket] {
                let lo = base.max(begin);
                let hi = (base + eqs[id].len()).min(begin + BITS);
                for (x, &e) in dst[lo - begin..hi - begin]
                    .iter_mut()
                    .zip(&eqs[id][lo - base..hi - base])
                {
                    *x += w * e;
                }
            }
        });
        let ids: Vec<_> = used
            .iter()
            .flat_map(|&i| i * (BITS / 64)..((i + 1) * (BITS / 64)).min(last_word))
            .collect();
        values.truncate(ids.len() * 64);
        let mut slots = vec![usize::MAX; SIZE / 64];
        for (k, &id) in ids.iter().enumerate() {
            slots[id] = 64 * k;
        }
        Self { ids, slots, values }
    }

    fn empty() -> Self {
        Self {
            slots: vec![usize::MAX; SIZE / 64],
            ids: vec![],
            values: vec![],
        }
    }

    fn span(&mut self, at: usize) -> &mut [F128] {
        let id = at / 64;
        let slot = &mut self.slots[id];
        if *slot == usize::MAX {
            *slot = self.values.len();
            self.ids.push(id);
            self.values.resize(*slot + 64, F128::ZERO);
        }
        &mut self.values[*slot + at % 64..*slot + 64]
    }
}

pub struct Wiring<C> {
    pub family: C,
    pub opens: C,
    pub position: Vec<F128>,
    pub row_y: Vec<F128>,
    // Keccak word relations all give bit z the same x^z multiplier.
    pub words: Vec<HashMap<usize, F128>>,
    pub gadgets: Vec<(Vec<F128>, C)>,
    pub rhs: F128,
}

fn iw(t: usize, l: usize) -> usize {
    t + 128 * l
}
fn term(e: usize, l: usize) -> usize {
    let s = 25 * e + l;
    iw(s / 14, 50 + s % 14)
}

struct Families<'a, V> {
    ts: &'a [Table],
    layout: &'a Layout,
    visit: V,
}

impl<V: FnMut(Option<usize>, usize)> Families<'_, V> {
    fn bit(&mut self, base: usize, row: usize, local: usize) {
        (self.visit)(Some(base + row), local);
    }
    fn port(&mut self, inst: usize, key: &str, bit: usize, row: usize, w: usize) {
        let t = &self.ts[inst];
        let f = &t.ports[key][bit];
        if f.bit {
            (self.visit)(None, w);
        }
        for &c in &f.columns {
            let (src, c, rr) = if c < t.views {
                if inst == SPARSE_CHALLENGE {
                    (SAMPLE_INDICES, c, row / 256)
                } else {
                    (HINT_ENDPOINTS, c, 0)
                }
            } else {
                (inst, c - t.views, row)
            };
            self.bit(self.layout.columns[src][c], rr, w);
        }
    }
}

fn visit_family(id: usize, tables: &[Table], layout: &Layout, visit: impl FnMut(Option<usize>, usize)) {
    let raw = layout.raw;
    let mut f = Families {
        ts: tables,
        layout,
        visit,
    };
    match id + 1 {
        1 => {
            for row in 0..1024 {
                for b in 0..18 {
                    let w = b + 32 * row;
                    f.port(RESPONSE, "f", b, row, w);
                    f.bit(raw[2], 256 + 18 * row + b, w);
                }
            }
        }
        8 => {
            for row in 0..1024 {
                for b in 0..6 {
                    let w = b + 8 * row;
                    f.bit(raw[4], 6 * row + b, w);
                    f.port(ROUNDING, "digit", b, row, w);
                }
            }
        }
        9 => {
            for s in 0..16 {
                for u in 0..336 {
                    for b in 0..23 {
                        let row = u + 512 * s;
                        let w = b + 32 * row;
                        let q = 24 * (u % 56) + b;
                        let a = if u / 56 < 5 {
                            iw(8 * s + u / 56 + 1, q / 64)
                        } else {
                            term(s, q / 64)
                        };
                        f.port(MATRIX_SAMPLING, "v", b, row, w);
                        f.bit(64 * a, q % 64, w);
                    }
                }
            }
        }
        10 => {
            for row in 0..8192 {
                for b in 0..9 {
                    let w = b + 16 * row;
                    f.port(MATRIX_SAMPLING, "ord", b, row, w);
                    if row % 512 > 0 {
                        f.port(MATRIX_SAMPLING, "nxt", b, row - 1, w);
                    }
                }
            }
        }
        11 => {
            for u in 0..264 {
                for b in 0..8 {
                    let w = b + 8 * u;
                    f.port(CHALLENGE_SAMPLING, "y", b, u, w);
                    let (a, byte) = if u < 128 {
                        (iw(79, (8 + u) / 8), (8 + u) % 8)
                    } else {
                        (term(19, (u - 128) / 8), (u - 128) % 8)
                    };
                    f.bit(a * 64, byte * 8 + b, w);
                }
            }
        }
        12 => {
            for row in 0..512 {
                for b in 0..6 {
                    let w = b + 8 * row;
                    f.port(CHALLENGE_SAMPLING, "n", b, row, w);
                    if row > 0 {
                        f.port(CHALLENGE_SAMPLING, "nxt", b, row - 1, w);
                    }
                }
            }
        }
        13 => {
            for n in 0..39 {
                let w = n;
                f.port(SAMPLE_INDICES, "s", 0, n, w);
                f.bit(64 * iw(79, 0), n, w);
            }
        }
        14 => {
            for row in 0..40 * 256 {
                for x in 0..2 {
                    let w = x + 2 * row;
                    f.port(SPARSE_CHALLENGE, "cur", x, row, w);
                    if row >= 256 {
                        f.port(SPARSE_CHALLENGE, "nxt", x, row - 256, w);
                    }
                }
            }
        }
        15 => {
            for s in 0..80 {
                for b in 0..8 {
                    let w = b + 8 * s;
                    f.port(HINT_DECODING, "y", b, s, w);
                    f.bit(raw[2], 8 * (2336 + s) + b, w);
                    let w = b + 8 * (s + 128);
                    f.port(HINT_DECODING, "py", b, s, w);
                    if s > 0 {
                        f.port(HINT_DECODING, "y", b, s - 1, w);
                    }
                }
            }
        }
        16 => {
            for k in 0..4 {
                for b in 0..8 {
                    let w = b + 8 * k;
                    f.port(HINT_ENDPOINTS, "e", 8 * k + b, 0, w);
                    f.bit(raw[2], 8 * (2416 + k) + b, w);
                }
            }
        }
        17 => {
            for q in 0..320 {
                let w = q;
                f.bit(raw[3], q, w);
                if (16..272).contains(&q) {
                    f.bit(raw[1], q - 16, w);
                }
            }
        }
        _ => unreachable!(),
    }
}

fn families<C: Coefficients>(tables: &[Table], layout: &Layout, scales: &[F128], tau: &[F128]) -> (C, F128) {
    let mut values = C::empty();
    let mut rhs = F128::ZERO;
    for id in std::iter::once(0).chain(7..17) {
        let mut weights = eq_table_serial(&tau[..DIMS[id]]);
        for w in &mut weights {
            *w *= scales[id];
        }
        visit_family(id, tables, layout, |address, local| match address {
            Some(address) => values.span(address)[0] += weights[local],
            None => rhs += weights[local],
        });
    }
    (values, rhs)
}

trait WordSink {
    type Weight: Copy;
    fn word(&mut self, pos: usize, address: usize, weight: Self::Weight);
    fn constant(&mut self, value: u64, weight: Self::Weight);
}

struct WordWeights<'a> {
    words: &'a mut [HashMap<usize, F128>],
    rhs: &'a mut F128,
}

impl WordSink for WordWeights<'_> {
    type Weight = F128;
    fn word(&mut self, pos: usize, address: usize, weight: F128) {
        *self.words[pos].entry(address).or_insert(F128::ZERO) += weight;
    }
    fn constant(&mut self, value: u64, weight: F128) {
        *self.rhs += F128::new(value, 0) * weight;
    }
}

struct Block<S> {
    pos: usize,
    p: usize,
    n: usize,
    raw: [usize; 5],
    sink: S,
}

impl<S: WordSink> Block<S> {
    fn block(&mut self, t: usize, l: usize, w: S::Weight) {
        let s = t / 8;
        let k = t % 8;
        let i = self.pos;
        let top = 1u64 << 63;
        let rw = |raw: [usize; 5], j: usize, l: usize| raw[j] / 64 + l;
        if k < 6 {
            if k == 0 {
                if l < 4 {
                    self.sink.word(i, rw(self.raw, 0, l), w);
                }
                if l == 4 {
                    self.sink.constant(((s % 4) | ((s / 4) << 8) | (0x1f << 16)) as u64, w);
                }
                if l == 20 {
                    self.sink.constant(top, w);
                }
            }
            return;
        }
        if l >= 17 {
            return;
        }
        let b = 2 * s + k - 6;
        match b {
            0..=9 => {
                if 17 * b + l < 164 {
                    self.sink.word(i, rw(self.raw, 0, 17 * b + l), w);
                } else if b == 9 && l == 11 {
                    self.sink.constant(0x1f, w);
                }
                if b == 9 && l == 16 {
                    self.sink.constant(top, w);
                }
            }
            10 => {
                if l < 8 {
                    self.sink.word(i, term(16, l), w);
                }
                if (8..13).contains(&l) {
                    self.sink.word(i, rw(self.raw, 3, l - 8), w);
                }
                if l == 12 {
                    self.sink.constant(0x1f << 16, w);
                }
                if l == 16 {
                    self.sink.constant(top, w);
                }
            }
            11..=17 => {
                let off = 17 * (b - 11) + l;
                if off < 8 {
                    self.sink.word(i, term(17, off), w);
                } else if off < 104 {
                    self.sink.word(i, rw(self.raw, 4, off - 8), w);
                } else if off == 104 {
                    self.sink.constant(0x1f, w);
                }
                if b == 17 && l == 16 {
                    self.sink.constant(top, w);
                }
            }
            18 => {
                if l < 4 {
                    self.sink.word(i, rw(self.raw, 2, l), w);
                }
                if l == 4 {
                    self.sink.constant(0x1f, w);
                }
                if l == 16 {
                    self.sink.constant(top, w);
                }
            }
            20..=30 => {
                let off = 17 * (b - 20) + l;
                let tag = if i < self.n {
                    crate::REAL_LEAF_LABEL
                } else {
                    crate::PADDING_LEAF_LABEL
                };
                match off {
                    0 => self.sink.constant(u64::from_le_bytes(tag[..8].try_into().unwrap()), w),
                    1 => self.sink.constant(
                        ((i as u64) << 32) | u64::from(u32::from_le_bytes(tag[8..].try_into().unwrap())),
                        w,
                    ),
                    2..=165 => self.sink.word(i, rw(self.raw, 0, off - 2), w),
                    166..=169 => self.sink.word(i, rw(self.raw, 1, off - 166), w),
                    170..=173 => self.sink.word(i, rw(self.raw, 2, off - 170), w),
                    174 => self.sink.constant(1, w),
                    186 => self.sink.constant(top, w),
                    _ => (),
                }
            }
            31 => {
                let tag = if i == 0 {
                    crate::STATEMENT_LABEL
                } else {
                    crate::NODE_LABEL
                };
                if l < 2 {
                    self.sink
                        .constant(u64::from_le_bytes(tag[8 * l..8 * l + 8].try_into().unwrap()), w);
                } else if i == 0 {
                    match l {
                        2 => self.sink.constant((self.n as u64) | ((self.p.ilog2() as u64) << 32), w),
                        3 | 8 => self.sink.constant(1, w),
                        4..=7 => self.sink.word(1, term(21, l - 4), w),
                        16 => self.sink.constant(top, w),
                        _ => (),
                    }
                } else {
                    match l {
                        2..=9 => {
                            let c = 2 * i + (l - 2) / 4;
                            self.sink
                                .word(c % self.p, term(if c < self.p { 21 } else { 20 }, (l - 2) % 4), w);
                        }
                        10 => self.sink.constant(1, w),
                        16 => self.sink.constant(top, w),
                        _ => (),
                    }
                }
            }
            _ => (),
        }
    }

    fn output(&mut self, t: usize, l: usize, w: S::Weight) {
        if t % 8 < 6 {
            let dst = if t % 8 < 5 { iw(t + 1, l) } else { term(t / 8, l) };
            self.sink.word(self.pos, dst, w);
        } else {
            let group = 2 * (t / 8) + t % 8 - 6;
            match group {
                9 | 10 | 17 | 19 | 30 | 31 => {
                    let e = match group {
                        9 => 16,
                        10 => 17,
                        17 => 18,
                        19 => 19,
                        30 => 20,
                        _ => 21,
                    };
                    self.sink.word(
                        self.pos,
                        if e == 18 && l < 4 {
                            self.raw[2] / 64 + l
                        } else {
                            term(e, l)
                        },
                        w,
                    );
                }
                _ => {
                    self.sink.word(self.pos, iw(permutation_slot(group + 1), l), w);
                    if group != 18 {
                        self.block(permutation_slot(group + 1), l, w);
                    }
                }
            }
        }
    }
}

pub(super) fn direct_words(
    n: usize,
    p: usize,
    raw: [usize; 5],
    digest: verifier::Digest,
    scales: &[F128],
    tau: &[F128],
    position: &[F128],
    inst: &[F128],
    rhs: &mut F128,
) -> Vec<HashMap<usize, F128>> {
    let mut words = vec![HashMap::new(); p];
    let weight = eq_table_serial(inst);
    let f18 = eq_table_serial(&tau[..10]);
    let f19 = eq_table_serial(&tau[..2]);
    for i in 0..p {
        let mut b = Block {
            pos: i,
            p,
            n,
            raw,
            sink: WordWeights { words: &mut words, rhs },
        };
        let heads = (0..16)
            .map(|s| 8 * s)
            .chain([0, 10, 11, 18, 20, 31].map(permutation_slot));
        for (h, t) in heads.enumerate() {
            for l in 0..25 {
                let w = scales[17] * position[i] * f18[l + 32 * h];
                b.sink.word(i, iw(t, l), w);
                b.block(t, l, w);
            }
        }
        if i == 0 {
            for l in 0..4 {
                let w = scales[18] * position[0] * f19[l];
                b.sink.word(0, term(21, l), w);
                b.sink.constant(digest.words()[l], w);
            }
        }
        for t in 0..128 {
            for l in 0..25 {
                let w = scales[19 + l] * weight[i + p * t];
                b.output(t, l, w);
            }
        }
    }
    words
}

// A K word contributes its polynomial basis at the six low (bit) coordinates.
fn word_coefficients<C: Coefficients>(entries: impl IntoIterator<Item = (usize, F128)>) -> C {
    let mut coefficients = C::empty();
    for (word, weight) in entries {
        for (bit, dst) in coefficients.span(64 * word)[..64].iter_mut().enumerate() {
            *dst = weight * F128::new(1u64 << bit, 0);
        }
    }
    coefficients
}

// F18 heads and output lanes each have one local word template. The header,
// tree children and position tag are the position-dependent exceptions.
fn template_words<C: Coefficients>(
    n: usize,
    p: usize,
    raw: [usize; 5],
    digest: verifier::Digest,
    scales: &[F128],
    tau: &[F128],
    position: &[F128],
    inst: &[F128],
    rhs: &mut F128,
    parts: &mut Vec<(Vec<F128>, C)>,
) -> Vec<HashMap<usize, F128>> {
    let bits = p.ilog2() as usize;
    let ip = eq_table_serial(&inst[..bits]);
    let it = eq_table_serial(&inst[bits..]);
    let f18 = eq_table_serial(&tau[..10]);
    let f19 = eq_table_serial(&tau[..2]);
    let heads = (0..16)
        .map(|s| 8 * s)
        .chain([0, 10, 11, 18, 20, 31].map(permutation_slot));
    let mut head = [HashMap::new()];
    let mut output = [HashMap::new()];
    let mut head_rhs = F128::ZERO;
    let mut output_rhs = F128::ZERO;
    let mut local = Block {
        pos: 0,
        p,
        n,
        raw,
        sink: WordWeights {
            words: &mut head,
            rhs: &mut head_rhs,
        },
    };
    for (h, t) in heads.enumerate() {
        for l in 0..25 {
            let w = scales[17] * f18[l + 32 * h];
            local.sink.word(0, iw(t, l), w);
            if t != permutation_slot(31) && !(t == permutation_slot(20) && l == 1) {
                local.block(t, l, w);
            }
        }
    }
    let mut local = Block {
        pos: 0,
        p,
        n,
        raw,
        sink: WordWeights {
            words: &mut output,
            rhs: &mut output_rhs,
        },
    };
    for (t, &wt) in it.iter().enumerate() {
        for l in 0..25 {
            local.output(t, l, scales[19 + l] * wt);
        }
    }
    let mut words = vec![HashMap::new(); p];
    for i in 0..p {
        *rhs += position[i] * head_rhs + ip[i] * output_rhs;
        let mut b = Block {
            pos: i,
            p,
            n,
            raw,
            sink: WordWeights { words: &mut words, rhs },
        };
        let w = position[i] * scales[17];
        b.block(permutation_slot(20), 1, w * f18[32 * 20 + 1]);
        for l in 0..25 {
            b.block(permutation_slot(31), l, w * f18[32 * 21 + l]);
        }
        if i == 0 {
            for l in 0..4 {
                let w = scales[18] * position[0] * f19[l];
                b.sink.word(0, term(21, l), w);
                b.sink.constant(digest.words()[l], w);
            }
        }
    }
    let [head] = head;
    let [output] = output;
    parts.push((position.to_vec(), word_coefficients(head)));
    parts.push((ip, word_coefficients(output)));
    words
}

impl<C: Coefficients> Wiring<C> {
    pub(super) fn new(
        n: usize,
        p: usize,
        tables: &[Table],
        layout: &Layout,
        digest: verifier::Digest,
        opens: &[Opening],
        boundary: &[Boundary],
        inst: &[F128],
        out: &[F128],
        mid: &[F128],
        word: F128,
        tau: &[F128],
        pos: &[F128],
        theta: F128,
    ) -> Self {
        assert_eq!(opens.len(), 615);
        assert_eq!(boundary.len(), 4);
        let scales = powers(theta, 685);
        let position = eq_table_serial(pos);
        let row_y = eq_table_serial(&opens[0].y);
        let (family, mut rhs) = families(tables, layout, &scales, tau);
        let open_table = C::openings(opens, &scales[45..], &mut rhs);
        let mut gadgets = boundary
            .iter()
            .map(|b| b.term(p, layout, tables, &scales, &mut rhs))
            .collect();
        let factored = C::fast();
        let mut words = if factored {
            template_words(
                n,
                p,
                layout.raw,
                digest,
                &scales,
                tau,
                &position,
                inst,
                &mut rhs,
                &mut gadgets,
            )
        } else {
            direct_words(n, p, layout.raw, digest, &scales, tau, &position, inst, &mut rhs)
        };
        if factored {
            let (lo, hi) = mid.split_at(p.ilog2() as usize);
            let words = eq_table_serial(hi)
                .into_iter()
                .enumerate()
                .map(|(wd, w)| (wd, w * scales[44]));
            gadgets.push((eq_table_serial(lo), word_coefficients(words)));
        } else {
            let weights = eq_table_serial(mid);
            for (a, v) in weights.into_iter().enumerate() {
                *words[a % p].entry(a / p).or_insert(F128::ZERO) += scales[44] * v;
            }
        }
        for l in 0..25 {
            rhs += scales[19 + l] * out[l];
        }
        rhs += scales[44] * word;
        Self {
            family,
            gadgets,
            opens: open_table,
            position,
            row_y,
            words,
            rhs,
        }
    }
}

#[cfg(test)]
#[path = "wiring_export.rs"]
mod wiring_export;
