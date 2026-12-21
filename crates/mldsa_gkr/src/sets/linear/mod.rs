//! Local stack coordinates. Shared views read the original port.
mod incidence;
mod words;
pub(crate) use words::Part;
pub use words::Word;

use crate::kernels::{family::LOGS, product::TABLES};
use crate::sets::{Params, Set, pack::Layout};
use crate::stack::{
    HINT_DECODING, HINT_ENDPOINTS, RESPONSE, ROUNDING, SAMPLE_INDICES, SAMPLER_OUTPUT,
    SPARSE_CHALLENGE, insert_side,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Port {
    pub region: usize,
    pub column: usize,
    pub row: usize,
}

#[derive(Clone, Copy)]
pub struct Region {
    pub first: usize,
    pub columns: usize,
    pub rows: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Bit {
    Address(usize),
    Public(bool),
}

pub struct Opening {
    pub table: usize,
    pub column: usize,
    pub base: usize,
    pub axes: std::ops::Range<usize>,
}

pub struct Map<'a> {
    layout: &'a Layout,
    p: &'static Params,
    regions: Vec<Region>,
}

impl<'a> Map<'a> {
    pub fn new(set: Set, layout: &'a Layout) -> Self {
        let p = set.params();
        let planes = &layout.planes;
        let n = planes.stages.len();
        assert_eq!(n, p.l + 2 * p.k + 1);
        let mut regions = Vec::new();
        let mut push = |first, columns, rows| {
            regions.push(Region {
                first,
                columns,
                rows,
            })
        };
        push(0, 1, 4096 * p.slots);
        push(planes.stages[0][0].output[0], n * 8 * 23, 256);
        push(planes.stages[0][0].aux[0], n * 8 * 26, 128);
        push(planes.quotient[0], 26, 2048);
        for (t, bases) in layout.tables.iter().zip(&planes.columns) {
            push(bases[0], bases.len(), 1 << t.rho);
        }
        for (base, size) in
            planes
                .raw
                .into_iter()
                .zip([64 * p.slots, 256, 128 * p.slots, 512, 8192])
        {
            push(base, 1, size);
        }
        Self { layout, p, regions }
    }

    pub fn regions(&self) -> &[Region] {
        &self.regions
    }

    pub fn address(&self, port: Port) -> Option<usize> {
        let r = self.regions.get(port.region)?;
        (port.column < r.columns && port.row < r.rows)
            .then(|| r.first + port.column * r.rows + port.row)
    }

    pub fn inverse(&self, address: usize) -> Option<Port> {
        self.regions.iter().enumerate().find_map(|(region, r)| {
            let i = address.checked_sub(r.first)?;
            (i < r.columns * r.rows).then(|| Port {
                region,
                column: i / r.rows,
                row: i % r.rows,
            })
        })
    }

    // Product order, with local row before position.
    pub fn factors(&self) -> [(usize, usize); 6] {
        TABLES.map(|id| (id, self.layout.tables[id].rho))
    }

    // The statement digest is a separate relation at position zero.
    pub fn digest_words(&self) -> [usize; 4] {
        std::array::from_fn(|lane| self.terminal(self.p.k * self.p.l + 5, lane))
    }

    pub fn column(&self, id: usize, c: usize, row: usize) -> Bit {
        let t = &self.layout.tables[id];
        assert!(row < 1 << t.rho && c < t.columns + t.public);
        if c >= t.columns {
            let b = c - t.columns;
            return Bit::Public(match (id, b) {
                (_, 0..8) => row >> b & 1 != 0,
                (HINT_DECODING, 8) => row != 0,
                (SPARSE_CHALLENGE, 8) => row % 256 == 256 - self.p.tau + row / 256,
                _ => unreachable!(),
            });
        }
        let (src, col, i) = if c >= t.views {
            (id, c - t.views, row)
        } else {
            match id {
                SPARSE_CHALLENGE => (SAMPLE_INDICES, c, row / 256),
                HINT_DECODING => (HINT_ENDPOINTS, c, 0),
                _ => unreachable!(),
            }
        };
        Bit::Address(self.layout.planes.columns[src][col] + i)
    }

    // Endpoint views use the endpoint opening itself. Sparse views use different axes.
    pub fn openings(&self) -> Vec<Opening> {
        let mut list = Vec::new();
        for (table, t) in self.layout.tables.iter().enumerate() {
            for (c, &base) in self.layout.planes.columns[table].iter().enumerate() {
                list.push(Opening {
                    table,
                    column: c + t.views,
                    base,
                    axes: 0..t.rho,
                });
            }
        }
        for (column, &base) in self.layout.planes.columns[SAMPLE_INDICES]
            .iter()
            .enumerate()
        {
            list.push(Opening {
                table: SPARSE_CHALLENGE,
                column,
                base,
                axes: 8..14,
            });
        }
        list
    }

    fn form(&self, id: usize, name: &str, b: usize, row: usize, mut emit: impl FnMut(Bit)) {
        let f = &self.layout.tables[id].ports[name][b];
        if f.bit {
            emit(Bit::Public(true));
        }
        for &c in &f.columns {
            emit(self.column(id, c, row));
        }
    }

    // XOR the terms of each input bit. Absent terms give zero, including dummy members.
    pub fn inputs(&self, family: usize, row: usize, mut emit: impl FnMut(usize, Bit)) {
        let l = &self.layout.planes;
        let p = self.p;
        assert!(row < 1 << LOGS[family]);
        emit(0, Bit::Public(true));
        if family == 3 {
            let (i, f) = (row / 256, row % 256);
            let mut word = |w: usize, bases: &[usize], r: usize| {
                for (b, &base) in bases.iter().enumerate() {
                    emit(1 + 23 * w + b, Bit::Address(base + r));
                }
            };
            if i < p.k {
                for j in 0..p.l {
                    word(j, &l.columns[SAMPLER_OUTPUT], 256 * (i * p.l + j) + f);
                }
                for (j, pi) in (0..p.l)
                    .chain([p.l + 2 * p.k, p.l + p.k + i, p.l + i])
                    .enumerate()
                {
                    word(p.l + j, &l.stages[pi][7].output, f);
                }
            }
            word(2 * p.l + 3, &l.quotient, row);
            return;
        }
        let Some(pi) = p.member(family, row / 1024) else {
            return;
        };
        let (h, j) = (row / 128 % 8, row % 128);
        let stages = &l.stages[pi];
        for w in 0..4 {
            let i = insert_side(j, h, w % 2);
            for b in 0..23 {
                let mut add = |term| emit(1 + 23 * w + b, term);
                if w >= 2 || h != 0 {
                    add(Bit::Address(
                        stages[if w >= 2 { h } else { h - 1 }].output[b] + i,
                    ));
                } else if pi < p.l {
                    self.form(RESPONSE, "zc", b, 256 * pi + i, add);
                } else if pi < p.l + p.k {
                    self.form(ROUNDING, "r", b, 256 * (pi - p.l) + i, add);
                } else if pi < p.l + 2 * p.k {
                    if b >= 13 {
                        add(Bit::Address(
                            l.raw[0] + 256 + 10 * (256 * (pi - p.l - p.k) + i) + b - 13,
                        ));
                    }
                } else if b == 0 || b >= 13 {
                    self.form(
                        SPARSE_CHALLENGE,
                        "cur",
                        usize::from(b >= 13),
                        256 * p.tau + i,
                        add,
                    );
                }
            }
        }
        for (b, &base) in stages[h].aux.iter().enumerate() {
            emit(93 + b, Bit::Address(base + j));
        }
    }
}
