use super::product::TABLES;
use crate::sets::{Batch, Params, pack::rows::Table};
use crate::stack::{HINT_DECODING, HINT_ENDPOINTS, SAMPLE_INDICES, SPARSE_CHALLENGE};
use primitives::field::{F192, powers};
use primitives::multilinear::eq_table_serial;

pub struct Rows {
    pub columns: Vec<u64>,
    pub residuals: Vec<u64>,
    pub leaves: Vec<F192>,
}

// One aligned group of at most 64 local rows. Shared columns broadcast a single bit.
pub(crate) fn fill_columns(
    b: &Batch,
    id: usize,
    pos: usize,
    start: usize,
    len: usize,
    columns: &mut [u64],
) -> u64 {
    let t = &b.layout.tables[id];
    let p = b.positions[pos].params;
    assert!(start.is_multiple_of(64) && (1..=64).contains(&len) && start + len <= 1 << t.rho);
    let mask = u64::MAX >> (64 - len);
    let plane = |base: usize| b.stack[(base / 64) * b.positions.len() + pos].0 >> (base % 64);
    let bases = &b.layout.planes.columns;
    assert_eq!(columns.len(), t.columns + t.public);
    if t.views != 0 {
        let (source, row) = match id {
            SPARSE_CHALLENGE => (SAMPLE_INDICES, start / 256),
            HINT_DECODING => (HINT_ENDPOINTS, 0),
            _ => unreachable!(),
        };
        for (dst, &o) in columns.iter_mut().zip(&bases[source][..t.views]) {
            *dst = (plane(o + row) & 1).wrapping_neg() & mask;
        }
    }
    let stored = &mut columns[t.views..t.columns];
    assert_eq!(stored.len(), bases[id].len());
    for (dst, &o) in stored.iter_mut().zip(&bases[id]) {
        *dst = plane(o + start) & mask;
    }
    if t.public != 0 {
        assert_eq!(t.public, 9);
        for bit in 0..8 {
            columns[t.columns + bit] =
                (0..len).fold(0, |v, j| v | ((((start + j) >> bit) & 1) as u64) << j);
        }
        let flag = match id {
            HINT_DECODING => mask & !u64::from(start == 0),
            SPARSE_CHALLENGE => {
                let rank = start / 256;
                let index = 256 - p.tau + rank;
                if rank < p.tau && index / 64 == start % 256 / 64 {
                    1 << (index % 64)
                } else {
                    0
                }
            }
            _ => unreachable!(),
        };
        columns[t.columns + 8] = flag & mask;
    }
    assert!(t.select.is_empty());
    mask
}

pub fn evaluate(b: &Batch, id: usize, pos: usize, start: usize, len: usize, beta: F192) -> Rows {
    let t = &b.layout.tables[id];
    let p = b.positions[pos].params;
    let mut columns = vec![0; t.columns + t.public];
    let mask = fill_columns(b, id, pos, start, len, &mut columns);
    let mut residuals = Vec::with_capacity(t.constraints());
    for (out, x, y) in &t.gates {
        residuals.push((columns[*out] ^ (x.eval(&columns) & y.eval(&columns))) & mask);
    }
    residuals.extend(t.zeros.iter().map(|f| f.eval(&columns) & mask));
    residuals.extend(
        t.products
            .iter()
            .map(|(x, y)| x.eval(&columns) & y.eval(&columns) & mask),
    );
    let mut leaves = vec![];
    if let Some(k) = TABLES.iter().position(|&i| i == id) {
        leaves.resize(len, F192::ONE);
        let mut active = mask
            & match k {
                0 => t.ports["em"][0].eval(&columns),
                1 => t.ports["eff"][0].eval(&columns),
                2 => t.ports["active"][0].eval(&columns),
                5 => t.ports["h"][0].eval(&columns),
                _ => mask,
            };
        while active != 0 {
            let j = active.trailing_zeros() as usize;
            active &= active - 1;
            if let Some(key) = selected(p, t, &columns, k, start + j, j) {
                leaves[j] = beta + F192::new(key | (pos as u64) << 40, 0, 0);
            }
        }
    }
    Rows {
        columns,
        residuals,
        leaves,
    }
}

fn selected(
    p: &Params,
    t: &Table,
    columns: &[u64],
    k: usize,
    row: usize,
    lane: usize,
) -> Option<u64> {
    let read = |port: &str| {
        t.ports[port]
            .iter()
            .rev()
            .fold(0, |v, f| (v << 1) | ((f.eval(columns) >> lane) & 1))
    };
    let streams = p.k * p.l;
    let (value, ordinal, stream, kind) = match k {
        0 if row / 512 < streams && row % 512 < 336 => (read("v"), read("ord") & 255, row / 512, 1),
        1 if row < 264 => (read("y"), read("n"), 0, 2),
        2 if row < p.hint_limit => (read("y"), read("poly"), 0, 3),
        3 if row < streams * 256 => (read("v"), (row % 256) as u64, row / 256, 1),
        4 if row < p.tau => (read("J"), row as u64, 0, 2),
        5 if row < p.k * 256 => ((row % 256) as u64, (row / 256) as u64, 0, 3),
        _ => return None,
    };
    Some(
        value
            | ordinal << 23
            | (stream as u64) << 32
            | kind << (32 + streams.next_power_of_two().ilog2()),
    )
}

// At the row step, after product reduction, combine the Boolean cube terms.
// Smaller domains occupy the all-ones slice of the omitted local coordinates.
pub fn sum(b: &Batch, beta: F192, points: &[Vec<F192>; 6], tau: &[F192], alpha: F192) -> F192 {
    let tables = &b.layout.tables;
    let log = tables.iter().map(|t| t.rho).max().unwrap();
    let count = tables.iter().map(Table::constraints).sum::<usize>();
    let weights = powers(alpha, count + 6);
    let positions = eq_table_serial(&tau[log..]);
    assert_eq!(positions.len(), b.positions.len());
    let mut offset = 0;
    let mut acc = F192::ZERO;
    for (id, t) in tables.iter().enumerate() {
        let local = eq_table_serial(&tau[..t.rho]);
        let factor = TABLES.iter().position(|&i| i == id).map(|k| {
            let (x, y) = points[k].split_at(t.rho);
            assert_eq!(y.len(), tau.len() - log);
            (weights[count + k], eq_table_serial(x), eq_table_serial(y))
        });
        for (pos, &w) in positions.iter().enumerate() {
            for first in (0..local.len()).step_by(64) {
                let group = evaluate(b, id, pos, first, local.len().min(64), beta);
                for (i, mut bits) in group.residuals.into_iter().enumerate() {
                    while bits != 0 {
                        acc +=
                            w * local[first + bits.trailing_zeros() as usize] * weights[offset + i];
                        bits &= bits - 1;
                    }
                }
                if let Some((scale, x, y)) = &factor {
                    let value: F192 = group
                        .leaves
                        .iter()
                        .zip(&x[first..])
                        .map(|(&v, &a)| v * a)
                        .sum();
                    acc += *scale * y[pos] * value;
                }
            }
        }
        offset += t.constraints();
    }
    acc
}
