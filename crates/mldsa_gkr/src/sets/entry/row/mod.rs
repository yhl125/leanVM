use super::product::Leaves;
use crate::common::{field_from_usize, fold_pair, stack_bit, to_scalar};
use crate::kernels::product::TABLES;
use crate::row::{Opening, byte_sums};
use crate::set_linear::Map;
use crate::sets::pack::rows::Table;
use crate::sets::{Batch, Params as Domain, Set};
use crate::stack::{
    HINT_DECODING, HINT_ENDPOINTS, MATRIX_SAMPLING, SAMPLE_INDICES, SPARSE_CHALLENGE,
};
use fiat_shamir_prover::ProverState as Ps;
use primitives::field::F192;
use primitives::{field::powers, multilinear::eq_table_serial};
use verifier::{Transcript, VerifierError, sumcheck};

mod dense;
mod grid;
type Grid = Vec<Vec<F192>>;

pub(super) fn public(domain: &Domain, t: &Table, row: usize) -> Vec<F192> {
    let streams = domain.k * domain.l;
    let tag = 1u64 << (32 + streams.next_power_of_two().ilog2());
    let mut out = Vec::new();
    match t.name.as_str() {
        "SPARSE_CHALLENGE" | "HINT_DECODING" => {
            out.extend((0..8).map(|i| field_from_usize((row >> i) & 1)));
            let flag = if t.name == "HINT_DECODING" {
                row != 0
            } else {
                row % 256 == 256 - domain.tau + row / 256
            };
            out.push(field_from_usize(flag as usize));
        }
        _ => (),
    }
    let (mask, word) = match t.name.as_str() {
        "MATRIX_SAMPLING" => (
            row / 512 < streams && row % 512 < 336,
            tag | ((row as u64 / 512) << 32),
        ),
        "CHALLENGE_SAMPLING" => (row < 264, 2 * tag),
        "HINT_DECODING" => (row < domain.hint_limit, 3 * tag),
        "SAMPLER_OUTPUT" => (
            row < streams * 256,
            tag | ((row as u64 / 256) << 32) | ((row as u64 % 256) << 23),
        ),
        "SAMPLE_INDICES" => (row < domain.tau, (2 * tag) | ((row as u64) << 23)),
        "ROUNDING" => (
            row < domain.k * 256,
            (3 * tag) | ((row as u64 / 256) << 23) | (row as u64 % 256),
        ),
        _ => (false, 0),
    };
    out.extend([field_from_usize(mask as usize), F192::new(word, 0, 0)]);
    out
}

fn weighted(t: &Table, cols: &[F192], public: &[F192], weights: &[F192]) -> F192 {
    let val = |f: &crate::sets::pack::rows::Form| {
        f.columns
            .iter()
            .fold(field_from_usize(f.bit as usize), |s, &c| {
                s + if c < t.columns {
                    cols[c]
                } else {
                    public[c - t.columns]
                }
            })
    };
    let mut alpha = weights.iter();
    let mut acc = F192::ZERO;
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

pub(super) fn leaf(t: &Table, cols: &[F192], public: &[F192], pos: F192, beta: F192) -> F192 {
    let [mask, gate, value] = leaf_parts(t, cols, public, pos, beta);
    F192::ONE + mask * gate * value
}

fn leaf_parts(t: &Table, cols: &[F192], public: &[F192], pos: F192, beta: F192) -> [F192; 3] {
    let form = |port: &str, i: usize| {
        let f = &t.ports[port][i];
        f.columns
            .iter()
            .fold(field_from_usize(f.bit as usize), |s, &c| s + cols[c])
    };
    let word = |port: &str, len: usize, start: usize| {
        (0..len)
            .map(|i| field_from_usize(1 << (start + i)) * form(port, i))
            .sum::<F192>()
    };
    let (gate, private) = match t.name.as_str() {
        "MATRIX_SAMPLING" => (form("em", 0), word("v", 23, 0) + word("ord", 8, 23)),
        "CHALLENGE_SAMPLING" => (form("eff", 0), word("y", 8, 0) + word("n", 6, 23)),
        "HINT_DECODING" => (form("active", 0), word("y", 8, 0) + word("poly", 3, 23)),
        "SAMPLER_OUTPUT" => (F192::ONE, word("v", 23, 0)),
        "SAMPLE_INDICES" => (F192::ONE, word("J", 8, 0)),
        "ROUNDING" => (form("h", 0), F192::ZERO),
        _ => unreachable!(),
    };
    let m = public.len();
    [
        public[m - 2],
        gate,
        F192::ONE + beta + public[m - 1] + private + pos,
    ]
}

fn pos_eval(y: &[F192]) -> F192 {
    y.iter()
        .enumerate()
        .map(|(i, &v)| field_from_usize(1 << (40 + i)) * v)
        .sum()
}

fn eq(a: &[F192], b: &[F192]) -> F192 {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).map(|(&x, &y)| F192::ONE + x + y).product()
}

struct Values {
    cols: Grid,
    public: Grid,
    rho: usize,
    pbits: usize,
}
impl Values {
    fn initial(domain: &Domain, t: &Table, p: usize) -> Self {
        Self {
            public: (0..1 << t.rho).map(|row| public(domain, t, row)).collect(),
            cols: vec![],
            rho: t.rho,
            pbits: p.ilog2() as usize,
        }
    }
    fn fold(&mut self, b: &Batch, i: usize, prefix: &[F192], r: F192) {
        let j = prefix.len();
        if j >= self.rho && j < b.layout.tables[MATRIX_SAMPLING].rho {
            return;
        }
        let pairs = (1usize
            << (self.rho + self.pbits
                - j.min(self.rho)
                - j.saturating_sub(b.layout.tables[MATRIX_SAMPLING].rho)))
            / 2;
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
    fn fold_grid(&mut self, b: &Batch, i: usize, prefix: &[F192], r: F192, ell: usize) {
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
    fn get(&self, b: &Batch, inst: usize, index: usize) -> Vec<F192> {
        if !self.cols.is_empty() {
            return self.cols[index].clone();
        }
        let t = &b.layout.tables[inst];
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
                b.layout.planes.columns[src][..t.views].iter().map(|&o| {
                    field_from_usize(stack_bit(&b.stack, b.positions.len(), pos, o + srow))
                }),
            );
        }
        out.extend(
            b.layout.planes.columns[inst]
                .iter()
                .map(|&o| field_from_usize(stack_bit(&b.stack, b.positions.len(), pos, o + row))),
        );
        out
    }
}

fn linear(a: &[F192], b: &[F192], x: F192) -> Vec<F192> {
    a.iter().zip(b).map(|(&a, &b)| fold_pair(a, b, x)).collect()
}
fn at(v: &[F192], prefix: &[F192], active: bool) -> (Vec<F192>, [F192; 5]) {
    let j = prefix.len();
    let fixed = eq(&v[..j], prefix);
    let weight = eq_table_serial(&v[j + usize::from(active)..]);
    (
        weight,
        std::array::from_fn(|i| {
            fixed
                * if active {
                    F192::ONE + v[j] + field_from_usize(i)
                } else {
                    F192::ONE
                }
        }),
    )
}

struct Params {
    domain: &'static Domain,
    log: usize,
    g: usize,
    rho: [usize; 6],
    tau: Vec<F192>,
    alpha: Vec<F192>,
    beta: F192,
    leaves: Leaves,
    indices: Vec<usize>,
}
impl Params {
    fn new(
        domain: &'static Domain,
        tau: Vec<F192>,
        alpha: F192,
        beta: F192,
        leaves: Leaves,
        tables: &[Table],
    ) -> Self {
        let mut indices = vec![0usize];
        for i in 0..tables.len() {
            indices.push(indices[i] + tables[i].constraints());
        }
        let g = *indices.last().unwrap();
        Self {
            domain,
            g,
            log: tables[MATRIX_SAMPLING].rho,
            rho: TABLES.map(|i| tables[i].rho),
            tau,
            alpha: powers(alpha, g + 6),
            beta,
            leaves,
            indices,
        }
    }
    fn target(&self) -> F192 {
        self.leaves
            .iter()
            .enumerate()
            .map(|(k, (_, v))| self.alpha[self.g + k] * *v)
            .sum()
    }
    fn rounds_chunk(
        &self,
        b: &Batch,
        inst: usize,
        v: &Values,
        prefix: &[F192],
        min_chunk: usize,
    ) -> [F192; 5] {
        let t = &b.layout.tables[inst];
        let j = prefix.len();
        let active = j < t.rho || j >= self.log;
        let s = t.rho.min(j);
        let y = if j > self.log {
            &prefix[self.log..]
        } else {
            &[]
        };
        let bound = [&prefix[..s], y].concat();
        let tau = [&self.tau[..t.rho], &self.tau[self.log..]].concat();
        let (rw, rc) = at(&tau, &bound, active);
        let (kw, kc, k) = match TABLES.iter().position(|&id| id == inst) {
            Some(k) => {
                let (w, c) = at(&self.leaves[k].0, &bound, active);
                (w, c, Some(k))
            }
            None => (vec![], [F192::ZERO; 5], None),
        };
        let pad: F192 = prefix[t.rho.min(j)..j.min(self.log)]
            .iter()
            .copied()
            .product();
        let pubrows: Vec<[Vec<F192>; 5]> = parallel::map_collect(
            if j < t.rho {
                v.public.len() / 2
            } else {
                v.public.len()
            },
            |row| {
                std::array::from_fn(|x| {
                    if j < t.rho {
                        linear(
                            &v.public[2 * row],
                            &v.public[2 * row + 1],
                            field_from_usize(x),
                        )
                    } else {
                        v.public[row].clone()
                    }
                })
            },
        );
        let chunk_size = (rw.len() / 32).clamp(min_chunk, 16);
        let result = parallel::map_reduce(
            rw.len().div_ceil(chunk_size),
            || [F192::ZERO; 5],
            |chunk| {
                let mut out = [F192::ZERO; 5];
                for idx in chunk * chunk_size..((chunk + 1) * chunk_size).min(rw.len()) {
                    let low = v.get(b, inst, idx << usize::from(active));
                    let high = if active {
                        v.get(b, inst, 2 * idx + 1)
                    } else {
                        Vec::new()
                    };
                    let row = idx % pubrows.len();
                    let pos = idx / pubrows.len();
                    let mut combined = vec![F192::ZERO; t.columns];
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
                        let sum = weighted(
                            t,
                            a,
                            public,
                            &self.alpha[self.indices[inst]..self.indices[inst + 1]],
                        );
                        let mut term = rw[idx] * rc[x] * sum;
                        if let Some(k) = k {
                            let py = if j < self.log {
                                F192::new((pos as u64) << 40, 0, 0)
                            } else {
                                pos_eval(y)
                                    + field_from_usize(1 << (40 + y.len())) * field_from_usize(x)
                                    + field_from_usize(pos << (41 + y.len()))
                            };
                            term += self.alpha[self.g + k]
                                * kw[idx]
                                * kc[x]
                                * leaf(t, a, public, py, self.beta);
                        }
                        out[x] += term;
                    }
                }
                out
            },
            |a, b| std::array::from_fn(|i| a[i] + b[i]),
        );
        std::array::from_fn(|i| {
            result[i]
                * pad
                * if active {
                    F192::ONE
                } else {
                    field_from_usize(i)
                }
        })
    }
}

fn openings(map: &Map, r: &[F192], log: usize, cols: &[Vec<F192>]) -> Vec<Opening> {
    map.openings()
        .into_iter()
        .map(|o| Opening {
            base: o.base,
            x: r[o.axes].to_vec(),
            y: r[log..].to_vec(),
            value: cols[o.table][o.column],
        })
        .collect()
}
fn terminal(params: &Params, tables: &[Table], r: &[F192], cols: &[Vec<F192>]) -> F192 {
    let mut acc = F192::ZERO;
    for i in 0..tables.len() {
        let t = &tables[i];
        let x = &r[..t.rho];
        let p = [x, &r[params.log..]].concat();
        let pad: F192 = r[t.rho..params.log].iter().copied().product();
        let weights = eq_table_serial(x);
        let mut pv = vec![F192::ZERO; public(params.domain, t, 0).len()];
        for (j, w) in weights.into_iter().enumerate() {
            for (dst, v) in pv.iter_mut().zip(public(params.domain, t, j)) {
                if v != F192::ZERO {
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
        acc +=
            pad * eq(&params.tau[..t.rho], x) * eq(&params.tau[params.log..], &r[params.log..]) * c;
        if let Some(k) = TABLES.iter().position(|&v| v == i) {
            acc += pad
                * params.alpha[params.g + k]
                * eq(&params.leaves[k].0, &p)
                * leaf(t, &cols[i], &pv, pos_eval(&r[params.log..]), params.beta);
        }
    }
    acc
}

fn coefficients(vals: [F192; 5]) -> [F192; 5] {
    let mut coeff = [F192::ZERO; 5];
    for i in 0..5 {
        let mut basis = [F192::ONE, F192::ZERO, F192::ZERO, F192::ZERO, F192::ZERO];
        let mut denom = F192::ONE;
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

pub fn prove(set: Set, ps: &mut Ps, b: &Batch, beta: F192, leaves: Leaves) -> Vec<Opening> {
    let bits = b.layout.tables[MATRIX_SAMPLING].rho + b.positions.len().ilog2() as usize;
    let params = Params::new(
        set.params(),
        ps.sample_vec(bits),
        ps.sample(),
        beta,
        leaves,
        &b.layout.tables,
    );
    let mut running = params.target();
    let mut values: Vec<_> = b
        .layout
        .tables
        .iter()
        .map(|t| Values::initial(set.params(), t, b.positions.len()))
        .collect();
    let plans: Vec<_> = b.layout.tables.iter().map(dense::Plan::new).collect();
    let grids: Vec<_> = b
        .layout
        .tables
        .iter()
        .enumerate()
        .map(|(i, t)| {
            (t.rho >= 6 && t.constraints() != 0)
                .then(|| grid::Accumulator::build(b, i, &params, 7.min(t.rho), &plans[i]))
        })
        .collect();
    let mut leaf_factors: Vec<_> = values
        .iter()
        .enumerate()
        .map(|(i, v)| {
            TABLES.iter().position(|&src| src == i).map(|k| {
                (
                    k,
                    grid::LeafFactors::new(b, i, v, beta, &params.leaves[k].0),
                )
            })
        })
        .collect();
    let mut pad_sum = [F192::ZERO; 9];
    let mut prefix = vec![];
    for j in 0..bits {
        let mut vals = [F192::ZERO; 5];
        for (i, v) in values.iter().enumerate() {
            let ell = 7.min(v.rho);
            let sums = if j > v.rho && j < params.log {
                let fixed: F192 = prefix[v.rho..j].iter().copied().product();
                std::array::from_fn(|x| field_from_usize(x) * fixed * pad_sum[i])
            } else if j < ell && (grids[i].is_some() || leaf_factors[i].is_some()) {
                let mut sums = grids[i]
                    .as_ref()
                    .map_or([F192::ZERO; 5], |grid| grid.rounds(&params.tau, &prefix));
                if let Some((k, factors)) = &leaf_factors[i] {
                    let leaf = factors.rounds(&params, *k, &prefix);
                    for (x, y) in sums.iter_mut().zip(leaf) {
                        *x += y;
                    }
                }
                sums
            } else if !v.cols.is_empty() {
                let mut sums = if b.layout.tables[i].constraints() == 0 {
                    [F192::ZERO; 5]
                } else {
                    plans[i].rounds_with_public(
                        &params,
                        i,
                        &b.layout.tables[i],
                        v,
                        &v.public,
                        &prefix,
                        false,
                    )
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
            if j == v.rho && j < params.log {
                pad_sum[i] = sums[1];
            }
            for k in 0..5 {
                vals[k] += sums[k];
            }
        }
        assert_eq!(
            vals[0] + vals[1],
            running,
            "row constraint sumcheck round {j}"
        );
        let coeff = coefficients(vals);
        ps.add_round_poly(&coeff, false);
        let r = ps.sample();
        running = coeff.iter().rev().fold(F192::ZERO, |s, &c| s * r + c);
        for (i, v) in values.iter_mut().enumerate() {
            let ell = 7.min(v.rho);
            if (grids[i].is_some() || leaf_factors[i].is_some()) && j < ell {
                v.fold_grid(b, i, &prefix, r, ell);
                if let Some((_, factors)) = &mut leaf_factors[i] {
                    if j + 1 == ell {
                        *factors = grid::LeafFactors::from_columns(&b.layout.tables[i], v, beta);
                    } else {
                        factors.fold(r);
                    }
                }
            } else {
                if (j < v.rho || j >= params.log)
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
    let expected = terminal(&params, &b.layout.tables, &prefix, &cols);
    assert_eq!(running, expected);
    let opens = openings(&Map::new(set, &b.layout), &prefix, params.log, &cols);
    let values = opens.iter().map(|v| v.value).collect::<Vec<_>>();
    ps.add_scalars(&values);
    opens
}

pub fn verify(
    set: Set,
    tr: &mut Transcript,
    p: usize,
    layout: &crate::sets::pack::Layout,
    beta: F192,
    leaves: Leaves,
) -> Result<Vec<Opening>, VerifierError> {
    let tables = &layout.tables;
    let bits = tables[MATRIX_SAMPLING].rho + p.ilog2() as usize;
    let params = Params::new(
        set.params(),
        tr.samples(bits).into_iter().map(F192::from).collect(),
        F192::from(tr.sample()),
        beta,
        leaves,
        tables,
    );
    let (r, claim) = sumcheck(tr, to_scalar(params.target()), 5, &vec![None; bits])?;
    let r: Vec<_> = r.into_iter().map(F192::from).collect();
    let mut cols = vec![];
    for i in 0..tables.len() {
        let t = &tables[i];
        let mut row = vec![F192::ZERO; t.views];
        row.extend(
            tr.next_scalars(t.columns - t.views)?
                .into_iter()
                .map(F192::from),
        );
        cols.push(row);
    }
    for cell in &mut cols[SPARSE_CHALLENGE][..11] {
        *cell = F192::from(tr.next_scalar()?);
    }
    let views = tables[HINT_DECODING].views;
    let he = cols[HINT_ENDPOINTS][..views].to_vec();
    cols[HINT_DECODING][..views].copy_from_slice(&he);
    if terminal(&params, tables, &r, &cols) != F192::from(claim) {
        return Err(VerifierError::KeccakLayer);
    }
    Ok(openings(&Map::new(set, layout), &r, params.log, &cols))
}
