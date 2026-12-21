use super::{Bit, Map};
use crate::sponge::permutation_slot;
use crate::stack::{
    CHALLENGE_SAMPLING, HINT_DECODING, HINT_ENDPOINTS, MATRIX_SAMPLING, RESPONSE, ROUNDING,
    SAMPLE_INDICES, SPARSE_CHALLENGE,
};

impl Map<'_> {
    // The family is a separate axis. Constants have only the low coordinate.
    pub fn incidences(&self, mut emit: impl FnMut(usize, usize, Bit)) {
        let p = self.p;
        let streams = p.k * p.l;
        let raw = self.layout.planes.raw;
        let mut edge = |family, local, term| {
            assert!(local < 1 << 20);
            if let Bit::Address(a) = term {
                assert!(a < p.bits);
            }
            emit(family, local, term)
        };
        macro_rules! port {
            ($family:expr,$index:expr,$table:expr,$name:expr,$bit:expr,$row:expr) => {
                self.form($table, $name, $bit, $row, |term| {
                    edge($family, $index, term)
                })
            };
        }
        for row in 0..256 * p.l {
            for b in 0..20 {
                let ix = 32 * row + b;
                port!(0, ix, RESPONSE, "f", b, row);
                edge(0, ix, Bit::Address(raw[2] + 8 * p.prefix + 20 * row + b));
            }
        }
        for row in 0..256 * p.k {
            for b in 0..4 {
                let ix = 8 * row + b;
                edge(7, ix, Bit::Address(raw[4] + 4 * row + b));
                port!(7, ix, ROUNDING, "digit", b, row);
            }
        }
        for s in 0..streams {
            for u in 0..336 {
                let row = 512 * s + u;
                for b in 0..23 {
                    let ix = 32 * row + b;
                    let q = 24 * (u % 56) + b;
                    let word = if u < 280 {
                        8 * s + u / 56 + 1 + p.slots * (q / 64)
                    } else {
                        self.terminal(s, q / 64)
                    };
                    port!(8, ix, MATRIX_SAMPLING, "v", b, row);
                    edge(8, ix, Bit::Address(64 * word + q % 64));
                }
            }
        }
        for row in 0..512 * streams {
            for b in 0..9 {
                let ix = 16 * row + b;
                port!(9, ix, MATRIX_SAMPLING, "ord", b, row);
                if row % 512 != 0 {
                    port!(9, ix, MATRIX_SAMPLING, "nxt", b, row - 1);
                }
            }
        }
        let second = permutation_slot(self.starts()[3] + 1);
        for ix in 0..264 * 8 {
            let word = if ix < 1024 {
                second + p.slots * (1 + ix / 64)
            } else {
                self.terminal(streams + 3, ix / 64 - 16)
            };
            port!(10, ix, CHALLENGE_SAMPLING, "y", ix % 8, ix / 8);
            edge(10, ix, Bit::Address(64 * word + ix % 64));
        }
        for row in 0..512 {
            for b in 0..6 {
                let ix = 8 * row + b;
                port!(11, ix, CHALLENGE_SAMPLING, "n", b, row);
                if row > 0 {
                    port!(11, ix, CHALLENGE_SAMPLING, "nxt", b, row - 1);
                }
            }
        }
        for rank in 0..p.tau {
            port!(12, rank, SAMPLE_INDICES, "s", 0, rank);
            edge(12, rank, Bit::Address(64 * second + rank));
        }
        for row in 0..256 * (p.tau + 1) {
            for b in 0..2 {
                let ix = 2 * row + b;
                port!(13, ix, SPARSE_CHALLENGE, "cur", b, row);
                if row >= 256 {
                    port!(13, ix, SPARSE_CHALLENGE, "nxt", b, row - 256);
                }
            }
        }
        let hint = raw[2] + 8 * p.hint_offset();
        for ix in 0..8 * p.hint_limit {
            let (row, b) = (ix / 8, ix % 8);
            port!(14, ix, HINT_DECODING, "y", b, row);
            edge(14, ix, Bit::Address(hint + ix));
            port!(14, ix + 1024, HINT_DECODING, "py", b, row);
            if row > 0 {
                port!(14, ix + 1024, HINT_DECODING, "y", b, row - 1);
            }
        }
        for ix in 0..8 * p.k {
            port!(15, ix, HINT_ENDPOINTS, "e", ix, 0);
            edge(15, ix, Bit::Address(hint + 8 * p.hint_limit + ix));
        }
        for ix in 0..320 {
            edge(16, ix, Bit::Address(raw[3] + ix));
            if (16..272).contains(&ix) {
                edge(16, ix, Bit::Address(raw[1] + ix - 16));
            }
        }
    }
}
