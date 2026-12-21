//! Family inputs and selected product leaves in local row order.
use super::{
    Params,
    witness::{Position, candidate},
};
use crate::{
    lattice::{Q, twiddle},
    stack::insert_side,
};

impl Params {
    pub fn member(&self, family: usize, index: usize) -> Option<usize> {
        match family {
            0 if index < self.l => Some(index),
            0 if index < self.l + self.k => Some(index + self.k),
            1 if index < self.k => Some(self.l + index),
            2 if index == 0 => Some(self.l + 2 * self.k),
            _ => None,
        }
    }
}

impl Position {
    pub fn butterfly(&self, pi: usize, h: usize, j: usize) -> [u32; 7] {
        let lo = insert_side(j, h, 0);
        let hi = insert_side(j, h, 1);
        let stages = &self.transforms[pi];
        let (a, b) = (stages[h][lo], stages[h][hi]);
        let product = twiddle(h, j) * b;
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
        .map(|v| v as u32)
    }

    pub fn forward_row(&self, family: usize, row: usize) -> [u32; 7] {
        self.params
            .member(family, row / 1024)
            .map_or([0; 7], |pi| self.butterfly(pi, row / 128 % 8, row % 128))
    }

    // The graph supplies the public one separately.
    pub fn pointwise(&self, row: usize, words: &mut [u32]) {
        let p = self.params;
        assert_eq!(words.len(), 2 * p.l + 4);
        let (i, f) = (row / 256, row % 256);
        if i >= p.k {
            words.fill(0);
            words[2 * p.l + 3] = Q as u32;
            return;
        }
        for j in 0..p.l {
            words[j] = self.matrix[i * p.l + j][f] as u32;
            words[p.l + j] = self.transforms[j][8][f] as u32;
        }
        words[2 * p.l..].copy_from_slice(&[
            self.transforms[p.l + 2 * p.k][8][f] as u32,
            self.transforms[p.l + p.k + i][8][f] as u32,
            self.transforms[p.l + i][8][f] as u32,
            self.quotients[i][f] as u32,
        ]);
    }

    // Start the six factors at one. Only the rows emitted here carry a key.
    pub fn keys(&self, pos: usize, mut emit: impl FnMut(usize, usize, u64)) {
        assert!(pos < 1 << 23);
        let p = self.params;
        let shift = 32 + (p.k * p.l).next_power_of_two().ilog2();
        let key = |v: usize, ord: usize, stream: usize, kind: u64| {
            v as u64 | (ord as u64) << 23 | (stream as u64) << 32 | kind << shift | (pos as u64) << 40
        };
        for (s, bytes) in self.matrix_bytes.iter().enumerate() {
            let mut ord = 0;
            for (u, b) in bytes.chunks_exact(3).enumerate() {
                let v = candidate(b);
                if v < Q {
                    emit(0, 512 * s + u, key(v as usize, ord, s, 1));
                    ord += 1;
                    if ord == 256 {
                        break;
                    }
                }
            }
        }
        let mut n = 0;
        for (u, &b) in self.ball_bytes[8..].iter().enumerate() {
            if usize::from(b) <= 256 - p.tau + n {
                emit(1, u, key(b.into(), n, 0, 2));
                n += 1;
                if n == p.tau {
                    break;
                }
            }
        }
        let mut slot = 0;
        for (i, poly) in self.hints.iter().enumerate() {
            for (j, &h) in poly.iter().enumerate() {
                if h == 1 {
                    emit(2, slot, key(j, i, 0, 3));
                    slot += 1;
                }
            }
        }
        for (s, poly) in self.matrix.iter().enumerate() {
            for (i, &v) in poly.iter().enumerate() {
                emit(3, 256 * s + i, key(v as usize, i, s, 1));
            }
        }
        for (rank, &j) in self.ranks.iter().enumerate() {
            emit(4, rank, key(j.into(), rank, 0, 2));
        }
        for (i, poly) in self.hints.iter().enumerate() {
            for (j, &h) in poly.iter().enumerate() {
                if h == 1 {
                    emit(5, 256 * i + j, key(j, i, 0, 3));
                }
            }
        }
    }
}
