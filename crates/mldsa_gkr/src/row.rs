use crate::parallel;
use crate::rows::Table;
use crate::stack::{
    CHALLENGE_SAMPLING, HINT_DECODING, HINT_ENDPOINTS, Layout, MATRIX_SAMPLING, ROUNDING, SAMPLE_INDICES,
    SAMPLER_OUTPUT, SPARSE_CHALLENGE,
};
use crate::witness::batch::Batch;
use crate::{
    common::{convert_scalar, eval_form, field_from_usize, fold_pair, stack_bit},
    product::{self, Leaves},
};
use stable_primitives::field::F128;
use stable_primitives::{field::powers, multilinear::eq_table_serial, transcript::ProverState as Ps};
use verifier::{Transcript, VerifierError, grinding_bits, sumcheck};

mod dense;
mod grid;
pub(crate) fn byte_sums(images: &[F128]) -> [F128; 256] {
    assert_eq!(images.len(), 8);
    let mut table = [F128::ZERO; 256];
    for (bit, &image) in images.iter().enumerate() {
        let size = 1 << bit;
        for mask in 0..size {
            table[size + mask] = table[mask] + image;
        }
    }
    table
}

// The six product leaves follow the 451 surviving row-constraint exponents.
// Product order is independent of contiguous-table declaration order.

const G: usize = 451;
const TABLES: [usize; 6] = [
    MATRIX_SAMPLING,
    CHALLENGE_SAMPLING,
    HINT_DECODING,
    SAMPLER_OUTPUT,
    SAMPLE_INDICES,
    ROUNDING,
];
type Grid = Vec<Vec<F128>>;

pub(super) fn public(t: &Table, row: usize) -> Vec<F128> {
    let mut out = Vec::new();
    match t.name.as_str() {
        "SPARSE_CHALLENGE" | "HINT_DECODING" => {
            out.extend((0..8).map(|i| field_from_usize((row >> i) & 1)));
            let flag = if t.name == "HINT_DECODING" {
                row != 0
            } else {
                row / 256 < 39 && row % 256 == 217 + row / 256
            };
            out.push(field_from_usize(flag as usize));
        }
        _ => (),
    }
    let (mask, word) = match t.name.as_str() {
        "MATRIX_SAMPLING" => (row % 512 < 336, (1 << 36) | ((row as u64 / 512) << 32)),
        "CHALLENGE_SAMPLING" => (row < 264, 2 << 36),
        "HINT_DECODING" => (row < 80, 3 << 36),
        "SAMPLER_OUTPUT" => (
            true,
            (1 << 36) | ((row as u64 / 256) << 32) | ((row as u64 % 256) << 23),
        ),
        "SAMPLE_INDICES" => (row < 39, (2 << 36) | ((row as u64) << 23)),
        "ROUNDING" => (true, (3 << 36) | ((row as u64 / 256) << 23) | (row as u64 % 256)),
        _ => (false, 0),
    };
    out.extend([field_from_usize(mask as usize), F128::new(word, 0)]);
    out
}

fn weighted(t: &Table, cols: &[F128], public: &[F128], weights: &[F128]) -> F128 {
    let val = |f: &crate::rows::Form| {
        f.columns.iter().fold(field_from_usize(f.bit as usize), |s, &c| {
            s + if c < t.columns { cols[c] } else { public[c - t.columns] }
        })
    };
    let mut alpha = weights.iter();
    let mut acc = F128::ZERO;
    for (c, l, r) in &t.gates {
        acc += *alpha.next().unwrap() * (cols[*c] + val(l) * val(r));
    }
    for f in &t.zeros {
        acc += *alpha.next().unwrap() * val(f);
    }
    for (l, r) in &t.products {
        acc += *alpha.next().unwrap() * (val(l) * val(r));
    }
    acc
}

pub(super) fn leaf(t: &Table, cols: &[F128], public: &[F128], pos: F128, beta: F128) -> F128 {
    let [mask, gate, value] = leaf_parts(t, cols, public, pos, beta);
    F128::ONE + mask * gate * value
}

fn leaf_parts(t: &Table, cols: &[F128], public: &[F128], pos: F128, beta: F128) -> [F128; 3] {
    let form = |port: &str, i: usize| eval_form(&t.ports[port][i], cols);
    let word = |port: &str, len: usize, start: usize| {
        (0..len)
            .map(|i| field_from_usize(1 << (start + i)) * form(port, i))
            .sum::<F128>()
    };
    let (gate, private) = match t.name.as_str() {
        "MATRIX_SAMPLING" => (form("em", 0), word("v", 23, 0) + word("ord", 8, 23)),
        "CHALLENGE_SAMPLING" => (form("eff", 0), word("y", 8, 0) + word("n", 6, 23)),
        "HINT_DECODING" => (form("active", 0), word("y", 8, 0) + word("poly", 2, 23)),
        "SAMPLER_OUTPUT" => (F128::ONE, word("v", 23, 0)),
        "SAMPLE_INDICES" => (F128::ONE, word("J", 8, 0)),
        "ROUNDING" => (form("h", 0), F128::ZERO),
        _ => unreachable!(),
    };
    let m = public.len();
    [public[m - 2], gate, F128::ONE + beta + public[m - 1] + private + pos]
}

fn pos_eval(y: &[F128]) -> F128 {
    y.iter()
        .enumerate()
        .map(|(i, &v)| field_from_usize(1 << (40 + i)) * v)
        .sum()
}

fn eq(a: &[F128], b: &[F128]) -> F128 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| F128::ONE + x + y).product()
}

struct Values {
    cols: Grid,
    public: Grid,
    rho: usize,
    pbits: usize,
}
impl Values {
    fn initial(t: &Table, p: usize) -> Self {
        Self {
            public: (0..1 << t.rho).map(|row| public(t, row)).collect(),
            ..Self::without_public(t, p)
        }
    }
    fn without_public(t: &Table, p: usize) -> Self {
        Self {
            cols: vec![],
            public: vec![],
            rho: t.rho,
            pbits: p.ilog2() as usize,
        }
    }
    fn fold(&mut self, b: &Batch, i: usize, prefix: &[F128], r: F128) {
        let j = prefix.len();
        if j >= self.rho && j < 14 {
            return;
        }
        let pairs = (1usize << (self.rho + self.pbits - j.min(self.rho) - j.saturating_sub(14))) / 2;
        if !self.cols.is_empty() {
            let chunk = 2 * (pairs / 32).clamp(1, 16);
            parallel::chunks_mut(&mut self.cols, chunk, |_, rows| {
                for [a, b] in rows.as_chunks_mut::<2>().0 {
                    for (x, &y) in a.iter_mut().zip(b.iter()) {
                        *x = fold_pair(*x, y, r);
                    }
                }
            });
            // Keep the even row from every pair and release its partner.
            for pair in 1..pairs {
                self.cols.swap(pair, 2 * pair);
            }
            self.cols.truncate(pairs);
        } else {
            self.cols = parallel::map_collect(pairs, |idx| {
                linear(&self.get(b, i, 2 * idx), &self.get(b, i, 2 * idx + 1), r)
            });
        }
        if j < self.rho && !self.public.is_empty() {
            self.public = parallel::map_collect(self.public.len() / 2, |idx| {
                linear(&self.public[2 * idx], &self.public[2 * idx + 1], r)
            });
        }
    }
    fn fold_grid(&mut self, b: &Batch, i: usize, prefix: &[F128], r: F128, ell: usize) {
        if prefix.len() + 1 == ell {
            let mut point = prefix.to_vec();
            point.push(r);
            self.cols = grid::materialize(b, i, &point);
        }
        if !self.public.is_empty() {
            self.public = parallel::map_collect(self.public.len() / 2, |k| {
                linear(&self.public[2 * k], &self.public[2 * k + 1], r)
            });
        }
    }
    fn get(&self, b: &Batch, inst: usize, index: usize) -> Vec<F128> {
        if !self.cols.is_empty() {
            return self.cols[index].clone();
        }
        let t = &b.tables[inst];
        let row = index % (1 << t.rho);
        let pos = index >> t.rho;
        let mut out = Vec::with_capacity(t.columns);
        if inst == SPARSE_CHALLENGE || inst == HINT_DECODING {
            let (src, srow) = if inst == SPARSE_CHALLENGE {
                (SAMPLE_INDICES, row / 256)
            } else {
                (HINT_ENDPOINTS, 0)
            };
            out.extend(
                b.layout.columns[src][..t.views]
                    .iter()
                    .map(|&o| field_from_usize(stack_bit(&b.stack, b.p, pos, o + srow))),
            );
        }
        out.extend(
            b.layout.columns[inst]
                .iter()
                .map(|&o| field_from_usize(stack_bit(&b.stack, b.p, pos, o + row))),
        );
        out
    }
}

fn linear(a: &[F128], b: &[F128], x: F128) -> Vec<F128> {
    a.iter().zip(b).map(|(&a, &b)| fold_pair(a, b, x)).collect()
}
fn at(v: &[F128], prefix: &[F128], active: bool) -> (Vec<F128>, [F128; 5]) {
    let j = prefix.len();
    let fixed = eq(&v[..j], prefix);
    let weight = eq_table_serial(&v[j + usize::from(active)..]);
    (
        weight,
        std::array::from_fn(|i| {
            fixed
                * if active {
                    F128::ONE + v[j] + field_from_usize(i)
                } else {
                    F128::ONE
                }
        }),
    )
}

struct Params {
    tau: Vec<F128>,
    alpha: Vec<F128>,
    beta: F128,
    leaves: Leaves,
    indices: Vec<usize>,
}
impl Params {
    fn new(tau: Vec<F128>, alpha: F128, beta: F128, leaves: Leaves, tables: &[Table]) -> Self {
        let mut indices = vec![0usize];
        for i in 0..tables.len() {
            indices.push(indices[i] + tables[i].constraints());
        }
        assert_eq!(indices.last(), Some(&G));
        Self {
            tau,
            alpha: powers(alpha, G + 6),
            beta,
            leaves,
            indices,
        }
    }
    fn target(&self) -> F128 {
        self.leaves
            .iter()
            .enumerate()
            .map(|(k, (_, v))| self.alpha[G + k] * *v)
            .sum()
    }
    fn rounds_chunk(&self, b: &Batch, inst: usize, v: &Values, prefix: &[F128], min_chunk: usize) -> [F128; 5] {
        let t = &b.tables[inst];
        let j = prefix.len();
        let active = j < t.rho || j >= 14;
        let s = t.rho.min(j);
        let y = if j > 14 { &prefix[14..] } else { &[] };
        let bound = [&prefix[..s], y].concat();
        let tau = [&self.tau[..t.rho], &self.tau[14..]].concat();
        let (rw, rc) = at(&tau, &bound, active);
        let (kw, kc, k) = match TABLES.iter().position(|&id| id == inst) {
            Some(k) => {
                let (w, c) = at(&self.leaves[k].0, &bound, active);
                (w, c, Some(k))
            }
            None => (vec![], [F128::ZERO; 5], None),
        };
        let pad: F128 = prefix[t.rho.min(j)..j.min(14)].iter().copied().product();
        let pubrows: Vec<[Vec<F128>; 5]> =
            parallel::map_collect(if j < t.rho { v.public.len() / 2 } else { v.public.len() }, |row| {
                std::array::from_fn(|x| {
                    if j < t.rho {
                        linear(&v.public[2 * row], &v.public[2 * row + 1], field_from_usize(x))
                    } else {
                        v.public[row].clone()
                    }
                })
            });
        let chunk_size = (rw.len() / 32).clamp(min_chunk, 16);
        let result = parallel::map_reduce(
            rw.len().div_ceil(chunk_size),
            || [F128::ZERO; 5],
            |chunk| {
                let mut out = [F128::ZERO; 5];
                for idx in chunk * chunk_size..((chunk + 1) * chunk_size).min(rw.len()) {
                    let low = v.get(b, inst, idx << usize::from(active));
                    let high = if active {
                        v.get(b, inst, 2 * idx + 1)
                    } else {
                        Vec::new()
                    };
                    let row = idx % pubrows.len();
                    let pos = idx / pubrows.len();
                    let mut combined = vec![F128::ZERO; t.columns];
                    for x in 0..5 {
                        let a = if active {
                            for c in 0..combined.len() {
                                combined[c] = fold_pair(low[c], high[c], field_from_usize(x));
                            }
                            &combined
                        } else {
                            &low
                        };
                        let public = &pubrows[row][x];
                        let sum = weighted(t, a, public, &self.alpha[self.indices[inst]..self.indices[inst + 1]]);
                        let mut term = rw[idx] * rc[x] * sum;
                        if let Some(k) = k {
                            let py = if j < 14 {
                                F128::new((pos as u64) << 40, 0)
                            } else {
                                pos_eval(y)
                                    + field_from_usize(1 << (40 + y.len())) * field_from_usize(x)
                                    + field_from_usize(pos << (41 + y.len()))
                            };
                            term += self.alpha[G + k] * kw[idx] * kc[x] * leaf(t, a, public, py, self.beta);
                        }
                        out[x] += term;
                    }
                }
                out
            },
            |a, b| std::array::from_fn(|i| a[i] + b[i]),
        );
        std::array::from_fn(|i| result[i] * pad * if active { F128::ONE } else { field_from_usize(i) })
    }
}

pub struct Opening {
    pub base: usize,
    pub x: Vec<F128>,
    pub y: Vec<F128>,
    pub value: F128,
}

fn openings(layout: &Layout, tables: &[Table], r: &[F128], cols: &[Vec<F128>]) -> Vec<Opening> {
    let mut out = vec![];
    for (i, bases) in layout.columns.iter().enumerate() {
        let t = &tables[i];
        for (&base, &value) in bases.iter().zip(&cols[i][t.views..]) {
            out.push(Opening {
                base,
                x: r[..t.rho].to_vec(),
                y: r[14..].to_vec(),
                value,
            });
        }
    }
    for (&base, &value) in layout.columns[SAMPLE_INDICES].iter().zip(&cols[SPARSE_CHALLENGE][..11]) {
        out.push(Opening {
            base,
            x: r[8..14].to_vec(),
            y: r[14..].to_vec(),
            value,
        });
    }
    out
}

fn terminal(params: &Params, tables: &[Table], r: &[F128], cols: &[Vec<F128>]) -> F128 {
    let mut acc = F128::ZERO;
    for i in 0..tables.len() {
        let t = &tables[i];
        let x = &r[..t.rho];
        let p = [x, &r[14..]].concat();
        let pad: F128 = r[t.rho..14].iter().copied().product();
        let weights = eq_table_serial(x);
        let mut pv = vec![F128::ZERO; public(t, 0).len()];
        for (j, w) in weights.into_iter().enumerate() {
            for (dst, v) in pv.iter_mut().zip(public(t, j)) {
                if v != F128::ZERO {
                    *dst += v * w;
                }
            }
        }
        let c = weighted(
            t,
            &cols[i],
            &pv,
            &params.alpha[params.indices[i]..params.indices[i + 1]],
        );
        acc += pad * eq(&params.tau[..t.rho], x) * eq(&params.tau[14..], &r[14..]) * c;
        if let Some(k) = TABLES.iter().position(|&v| v == i) {
            acc += pad
                * params.alpha[G + k]
                * eq(&params.leaves[k].0, &p)
                * leaf(t, &cols[i], &pv, pos_eval(&r[14..]), params.beta);
        }
    }
    acc
}

fn coefficients(vals: [F128; 5]) -> [F128; 5] {
    let mut coeff = [F128::ZERO; 5];
    for i in 0..5 {
        let mut basis = [F128::ONE, F128::ZERO, F128::ZERO, F128::ZERO, F128::ZERO];
        let mut denom = F128::ONE;
        for (deg, j) in (0..5).filter(|j| *j != i).enumerate() {
            for k in (1..=deg + 1).rev() {
                basis[k] = basis[k - 1] + field_from_usize(j) * basis[k];
            }
            basis[0] *= field_from_usize(j);
            denom *= field_from_usize(i ^ j);
        }
        for k in 0..5 {
            coeff[k] += basis[k] * vals[i] * denom.inv();
        }
    }
    coeff
}

pub fn prove(ps: &mut Ps, b: &Batch, beta: F128, leaves: Leaves) -> Vec<Opening> {
    let bits = 14 + b.p.ilog2() as usize;
    ps.grind(grinding_bits((bits + G + 5) as u128));
    let params = Params::new(ps.sample_vec(bits), ps.sample(), beta, leaves, &b.tables);
    let mut running = params.target();
    let mut values: Vec<_> = b.tables.iter().map(|t| Values::initial(t, b.p)).collect();
    let plans: Vec<_> = b.tables.iter().map(dense::Plan::new).collect();
    let grids: Vec<_> = b
        .tables
        .iter()
        .enumerate()
        .map(|(i, t)| {
            (t.rho >= 6 && t.constraints() != 0)
                .then(|| grid::Accumulator::build(b, i, &values[i], &params, 7.min(t.rho), &plans[i]))
        })
        .collect();
    let mut leaf_factors: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(i, v)| {
            TABLES
                .iter()
                .position(|&src| src == i)
                .map(|k| (k, grid::LeafFactors::new(b, i, v, beta, &params.leaves[k].0)))
        })
        .collect();
    let mut pad_sum = [F128::ZERO; 9];
    let mut prefix = vec![];
    for j in 0..bits {
        let mut vals = [F128::ZERO; 5];
        for (i, v) in values.iter().enumerate() {
            let ell = 7.min(v.rho);
            let sums = if j > v.rho && j < 14 {
                let fixed: F128 = prefix[v.rho..j].iter().copied().product();
                std::array::from_fn(|x| field_from_usize(x) * fixed * pad_sum[i])
            } else if j < ell && (grids[i].is_some() || leaf_factors[i].is_some()) {
                let mut sums = grids[i]
                    .as_ref()
                    .map_or([F128::ZERO; 5], |grid| grid.rounds(&params.tau, &prefix));
                if let Some((k, factors)) = &leaf_factors[i] {
                    let leaf = factors.rounds(&params, *k, &prefix);
                    for (x, y) in sums.iter_mut().zip(leaf) {
                        *x += y;
                    }
                }
                sums
            } else if !v.cols.is_empty() {
                let mut sums = if b.tables[i].constraints() == 0 {
                    [F128::ZERO; 5]
                } else {
                    plans[i].rounds_with_public(&params, i, &b.tables[i], v, &v.public, &prefix, false)
                };
                if let Some((k, factors)) = &leaf_factors[i] {
                    let leaves = factors.rounds(&params, *k, &prefix);
                    for (x, y) in sums.iter_mut().zip(leaves) {
                        *x += y;
                    }
                }
                sums
            } else {
                params.rounds_chunk(b, i, v, &prefix, 1)
            };
            if j == v.rho && j < 14 {
                pad_sum[i] = sums[1];
            }
            for k in 0..5 {
                vals[k] += sums[k];
            }
        }
        assert_eq!(vals[0] + vals[1], running, "row constraint sumcheck round {j}");
        let coeff = coefficients(vals);
        ps.add_round_poly(&coeff, false);
        let r = ps.sample();
        running = coeff.iter().rev().fold(F128::ZERO, |s, &c| s * r + c);
        for (i, v) in values.iter_mut().enumerate() {
            let ell = 7.min(v.rho);
            if (grids[i].is_some() || leaf_factors[i].is_some()) && j < ell {
                v.fold_grid(b, i, &prefix, r, ell);
                if let Some((_, factors)) = &mut leaf_factors[i] {
                    if j + 1 == ell {
                        *factors = grid::LeafFactors::from_columns(&b.tables[i], v, beta);
                    } else {
                        factors.fold(r);
                    }
                }
            } else {
                if (j < v.rho || j >= 14)
                    && let Some((_, f)) = &mut leaf_factors[i]
                {
                    f.fold(r);
                }
                v.fold(b, i, &prefix, r);
            }
        }
        prefix.push(r);
    }
    let cols = values
        .into_iter()
        .map(|mut v| v.cols.pop().unwrap())
        .collect::<Vec<_>>();
    let expected = terminal(&params, &b.tables, &prefix, &cols);
    assert_eq!(running, expected);
    let opens = openings(&b.layout, &b.tables, &prefix, &cols);
    let values = opens.iter().map(|v| v.value).collect::<Vec<_>>();
    ps.add_scalars(&values);
    opens
}

pub fn verify(
    tr: &mut Transcript,
    p: usize,
    tables: &[Table],
    layout: &Layout,
    beta: F128,
    leaves: Leaves,
) -> Result<Vec<Opening>, VerifierError> {
    let bits = 14 + p.ilog2() as usize;
    tr.grind_check(grinding_bits((bits + G + 5) as u128))?;
    let params = Params::new(
        tr.samples(bits).into_iter().map(convert_scalar).collect(),
        convert_scalar(tr.sample()),
        beta,
        leaves,
        tables,
    );
    let (r, claim) = sumcheck(tr, convert_scalar(params.target()), 5, &vec![None; bits])?;
    let r: Vec<_> = r.into_iter().map(convert_scalar).collect();
    let mut cols = vec![];
    for i in 0..tables.len() {
        let t = &tables[i];
        let mut row = vec![F128::ZERO; t.views];
        row.extend(
            tr.next_scalars(t.columns - t.views)?
                .into_iter()
                .map(convert_scalar::<_, F128>),
        );
        cols.push(row);
    }
    for cell in &mut cols[SPARSE_CHALLENGE][..11] {
        *cell = convert_scalar(tr.next_scalar()?);
    }
    let he = cols[HINT_ENDPOINTS][..32].to_vec();
    cols[HINT_DECODING][..32].copy_from_slice(&he);
    if terminal(&params, tables, &r, &cols) != convert_scalar(claim) {
        return Err(VerifierError::KeccakLayer);
    }
    Ok(openings(layout, tables, &r, &cols))
}

#[cfg(test)]
#[test]
fn compact_contiguous_rounds_match_scalar_views() {
    let b = crate::witness::batch::build(&[*crate::PADDING_RECORD], crate::schedule::preflight(1).unwrap()).unwrap();
    let field = |i: usize| F128::new(i as u64 + 17, (i as u64 + 7) * 53611);
    let leaves = std::array::from_fn(|k| {
        (
            (0..crate::product::RHO[k] + 4).map(|i| field(10 * k + i)).collect(),
            F128::ZERO,
        )
    });
    let params = Params::new((0..18).map(field).collect(), field(101), field(102), leaves, &b.tables);
    for (i, t) in b.tables.iter().enumerate() {
        let mut v = Values::initial(t, b.p);
        let plan = dense::Plan::new(t);
        let grid = (t.rho >= 6 && t.constraints() != 0)
            .then(|| grid::Accumulator::build(&b, i, &v, &params, 7.min(t.rho), &plan));
        let mut leaves = TABLES
            .iter()
            .position(|&id| id == i)
            .map(|k| (k, grid::LeafFactors::new(&b, i, &v, params.beta, &params.leaves[k].0)));
        let mut prefix = vec![];
        if t.rho == 0 {
            prefix.extend((0..14).map(field));
            v.fold(&b, i, &prefix, field(31));
            prefix.push(field(31));
            assert_eq!(
                plan.rounds(&params, i, t, &v, &prefix, false),
                params.rounds_chunk(&b, i, &v, &prefix, 1)
            );
            continue;
        }
        for j in 0..2 {
            let mut optimized = grid
                .as_ref()
                .map_or([F128::ZERO; 5], |g| g.rounds(&params.tau, &prefix));
            if let Some((k, f)) = &mut leaves {
                let leaf = f.rounds(&params, *k, &prefix);
                for (s, v) in optimized.iter_mut().zip(leaf) {
                    *s += v;
                }
                f.fold(field(31 + j));
            }
            assert_eq!(
                optimized,
                params.rounds_chunk(&b, i, &v, &prefix, 1),
                "{} round {j}",
                t.name
            );
            v.fold(&b, i, &prefix, field(31 + j));
            prefix.push(field(31 + j));
        }
        if let Some((k, _)) = leaves {
            while prefix.len() < 7.min(t.rho) {
                let r = field(31 + prefix.len());
                v.fold(&b, i, &prefix, r);
                prefix.push(r);
            }
            let mut factors = grid::LeafFactors::from_columns(t, &v, params.beta);
            for j in prefix.len()..18 {
                let rows = plan.rounds(&params, i, t, &v, &prefix, false);
                let leaf = factors.rounds(&params, k, &prefix);
                assert_eq!(
                    std::array::from_fn::<_, 5, _>(|x| rows[x] + leaf[x]),
                    params.rounds_chunk(&b, i, &v, &prefix, 1),
                    "{} round {j}",
                    t.name
                );
                let r = field(31 + j);
                if j < t.rho || j >= 14 {
                    factors.fold(r);
                }
                v.fold(&b, i, &prefix, r);
                prefix.push(r);
            }
        } else {
            assert_eq!(
                plan.rounds(&params, i, t, &v, &prefix, false),
                params.rounds_chunk(&b, i, &v, &prefix, 1)
            );
        }
    }
}
