//! Share XOR subexpressions of the Appendix A forms. Each table entry holds
//! both line endpoints, so three products give its entire quadratic.
use super::*;
use crate::parallel;
use crate::rows::Form;
use stable_primitives::field::{F128Unreduced, dot};
use std::collections::HashMap;

use stable_primitives::field::lanes::{Acc8, F128x8};

type Line = [F128; 2];

struct Forms {
    start: usize,
    ops: Vec<(usize, usize)>,
    ids: HashMap<(usize, usize), usize>,
}
impl Forms {
    fn pair(&mut self, a: usize, b: usize) -> usize {
        *self.ids.entry((a, b)).or_insert_with(|| {
            self.ops.push((a, b));
            self.start + self.ops.len() - 1
        })
    }
    fn subset(&mut self, cols: &[usize]) -> usize {
        if cols.len() == 1 {
            return cols[0];
        }
        let bit = (cols[0] ^ cols[cols.len() - 1]).ilog2();
        let cut = cols.partition_point(|c| (c >> bit) & 1 == 0);
        let a = self.subset(&cols[..cut]);
        let b = self.subset(&cols[cut..]);
        self.pair(a, b)
    }
    fn form(&mut self, f: &Form) -> usize {
        if f.columns.is_empty() {
            return self.start - 2 + usize::from(f.bit);
        }
        let mut cols = f.columns.clone();
        cols.sort_unstable();
        let id = self.subset(&cols);
        if f.bit { self.pair(id, self.start - 1) } else { id }
    }
}

pub(super) struct Plan {
    pub(super) ops: Vec<(usize, usize)>,
    pub(super) products: Vec<(usize, usize, usize)>,
    linear: Vec<(usize, usize)>,
    // Choice form, first public bit, first constraint weight, number of bits.
    pub(super) choices: Vec<(usize, usize, usize, usize)>,
}
impl Plan {
    pub(super) fn new(t: &Table) -> Self {
        let mut f = Forms {
            start: t.columns + t.public + 2,
            ops: vec![],
            ids: HashMap::new(),
        };
        let mut products = vec![];
        let mut linear = vec![];
        let mut choices = vec![];
        let mut g = 0;
        for (o, l, r) in &t.gates {
            linear.push((*o, g));
            products.push((f.form(l), f.form(r), g));
            g += 1;
        }
        let mut pt = 0;
        for s in &t.select {
            for choice in &s.choices {
                choices.push((f.form(choice), pt, g, s.bits.len()));
                pt += s.bits.len();
            }
            for bit in &s.bits {
                linear.push((f.form(bit), g));
                g += 1;
            }
        }
        for z in &t.zeros {
            linear.push((f.form(z), g));
            g += 1;
        }
        for (l, r) in &t.products {
            products.push((f.form(l), f.form(r), g));
            g += 1;
        }
        Self {
            ops: f.ops,
            products,
            linear,
            choices,
        }
    }

    #[cfg(test)]
    pub(super) fn rounds(
        &self,
        params: &Params,
        inst: usize,
        t: &Table,
        v: &Values,
        prefix: &[F128],
        base: bool,
    ) -> [F128; 5] {
        self.rounds_with_public(params, inst, t, v, &v.public, prefix, base)
    }

    pub(super) fn rounds_with_public(
        &self,
        params: &Params,
        inst: usize,
        t: &Table,
        v: &Values,
        public_rows: &Grid,
        prefix: &[F128],
        base: bool,
    ) -> [F128; 5] {
        let j = prefix.len();
        let active = j < t.rho || j >= 14;
        let y = &prefix[j.min(14)..];
        let bound = [&prefix[..t.rho.min(j)], y].concat();
        let tau = [&params.tau[..t.rho], &params.tau[14..]].concat();
        let (rw, rc) = at(&tau, &bound, active);
        let weights = &params.alpha[params.indices[inst]..params.indices[inst + 1]];
        let rows = public_rows.len() >> usize::from(j < t.rho);
        let public = |k, side| &public_rows[if j < t.rho { 2 * k + side } else { k }];
        let selections = parallel::map_collect(rows, |k| {
            self.choices
                .iter()
                .map(|&(_, p, g, n)| std::array::from_fn(|s| dot(&public(k, s)[p..p + n], &weights[g..g + n])))
                .collect::<Vec<Line>>()
        });
        let chunk = (rw.len() / 32).clamp(1, 16);
        let sums = parallel::map_reduce(
            rw.len().div_ceil(chunk),
            || [F128::ZERO; 3],
            |block| {
                let mut vals = Vec::<Line>::with_capacity(t.columns + t.public + 2 + self.ops.len());
                let mut sums = [F128::ZERO; 3];
                for i in block * chunk..((block + 1) * chunk).min(rw.len()) {
                    let a = i << usize::from(active);
                    let b = a + usize::from(active);
                    vals.clear();
                    vals.extend(v.cols[a].iter().zip(&v.cols[b]).map(|(&x, &y)| [x, y]));
                    let k = i % rows;
                    vals.extend((0..t.public).map(|c| [public(k, 0)[c], public(k, 1)[c]]));
                    vals.extend([[F128::ZERO; 2], [F128::ONE; 2]]);
                    for &(a, b) in &self.ops {
                        let [x, y] = vals[a];
                        vals.push([x + vals[b][0], y + vals[b][1]]);
                    }
                    let mut acc = [F128Unreduced::ZERO; 3];
                    for &(id, g) in &self.linear {
                        for s in 0..2 {
                            acc[s] ^= weights[g].mul_unreduced(vals[id][s]);
                        }
                    }
                    let mut lane_sums = [Acc8::ZERO; 3];
                    if base {
                        for &(l, r, g) in &self.products {
                            let [a, b] = vals[l];
                            let [c, d] = vals[r];
                            for (s, value) in [a * c, b * d, (a + b) * (c + d)].into_iter().enumerate() {
                                acc[s] ^= weights[g].mul_unreduced(value);
                            }
                        }
                    } else {
                        let (octets, tail) = self.products.as_chunks::<8>();
                        for octet in octets {
                            let w = F128x8::from_array(&octet.map(|(_, _, g)| weights[g]));
                            let left = octet.map(|(l, _, _)| vals[l]);
                            let right = octet.map(|(_, r, _)| vals[r]);
                            let a = w * F128x8::from_array(&left.map(|v| v[0]));
                            let b = w * F128x8::from_array(&left.map(|v| v[1]));
                            let c = F128x8::from_array(&right.map(|v| v[0]));
                            let d = F128x8::from_array(&right.map(|v| v[1]));
                            lane_sums[0] += a.mul_unreduced(c);
                            lane_sums[1] += b.mul_unreduced(d);
                            lane_sums[2] += (a + b).mul_unreduced(c + d);
                        }
                        for &(l, r, g) in tail {
                            let [a, b] = vals[l].map(|x| weights[g] * x);
                            let [c, d] = vals[r];
                            acc[0] ^= a.mul_unreduced(c);
                            acc[1] ^= b.mul_unreduced(d);
                            acc[2] ^= (a + b).mul_unreduced(c + d);
                        }
                    }
                    for (&(l, ..), &[c, d]) in self.choices.iter().zip(&selections[k]) {
                        let [a, b] = vals[l];
                        acc[0] ^= a.mul_unreduced(c);
                        acc[1] ^= b.mul_unreduced(d);
                        acc[2] ^= (a + b).mul_unreduced(c + d);
                    }
                    for s in 0..3 {
                        sums[s] += rw[i] * (acc[s].reduce() + lane_sums[s].sum());
                    }
                }
                sums
            },
            |a, b| std::array::from_fn(|i| a[i] + b[i]),
        );
        let pad: F128 = prefix[t.rho.min(j)..j.min(14)].iter().copied().product();
        std::array::from_fn(|i| {
            let x = field_from_usize(i);
            let val = fold_pair(sums[0], sums[1], x) + (x * x + x) * sums[2];
            val * rc[i] * pad * if active { F128::ONE } else { x }
        })
    }
}
