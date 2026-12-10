use crate::gkr::BoundaryClaim;
use crate::rows::Table;
use crate::stack::{FAMILIES, Layout, RESPONSE, ROUNDING, SAMPLER_OUTPUT, SPARSE_CHALLENGE};
use crate::{
    common::{convert_scalar, field_from_usize},
    wiring::Coefficients,
};
use stable_primitives::field::F128;
use stable_primitives::multilinear::eq_table_serial;

pub struct Boundary {
    pub family: usize,
    pub mu: [F128; 16],
    pub point: Vec<F128>,
    pub weights: Vec<F128>,
    pub targets: Vec<F128>,
}

impl Boundary {
    pub fn new(family: usize, (c, targets): (BoundaryClaim, Vec<experimental_primitives::field::F128>)) -> Self {
        Self {
            family,
            mu: c.mu.map(convert_scalar),
            point: c.point.into_iter().map(convert_scalar).collect(),
            weights: c.weights.into_iter().map(convert_scalar).collect(),
            targets: targets.into_iter().map(convert_scalar).collect(),
        }
    }

    pub fn term<C: Coefficients>(
        &self,
        p: usize,
        layout: &Layout,
        tables: &[Table],
        scales: &[F128],
        rhs: &mut F128,
    ) -> (Vec<F128>, C) {
        let hi = p.ilog2() as usize - 4;
        let pos = eq_table_serial(&self.point[..hi])
            .into_iter()
            .flat_map(|v| self.mu.map(|m| m * v))
            .collect();
        let mu_sum: F128 = self.mu.iter().copied().sum();
        let mut coeff = C::empty();
        let w = &self.weights;
        let first = 660 + 8 * self.family;
        for (i, &value) in self.targets.iter().enumerate() {
            *rhs += scales[first + i] * (value + w[0] * mu_sum);
        }
        let local = &self.point[hi..];
        if self.family == 3 {
            let freq = eq_table_serial(&local[..8]);
            for (l, e) in eq_table_serial(&local[8..]).into_iter().enumerate() {
                let s = e * scales[first];
                for bit in 0..23 {
                    for j in 0..4 {
                        coeff.add_open(
                            layout.columns[SAMPLER_OUTPUT][bit] + 256 * (4 * l + j),
                            &freq,
                            s * w[1 + 23 * j + bit],
                        );
                        coeff.add_open(layout.stages[j][7].output[bit], &freq, s * w[1 + 23 * (4 + j) + bit]);
                    }
                    for (v, pi) in [(8, 12), (9, 8 + l), (10, 4 + l)] {
                        coeff.add_open(layout.stages[pi][7].output[bit], &freq, s * w[1 + 23 * v + bit]);
                    }
                }
                for bit in 0..26 {
                    coeff.add_open(layout.quotient[bit] + 256 * l, &freq, s * w[254 + bit]);
                }
            }
            return (pos, coeff);
        }

        let ord = eq_table_serial(&local[..7]);
        let members = eq_table_serial(&local[10..]);
        for h in 0..8 {
            if scales[first + h] == F128::ZERO {
                continue;
            }
            for side in 0..2 {
                let mut pt = local[..7].to_vec();
                pt.insert(7 - h, field_from_usize(side));
                let pair = eq_table_serial(&pt);
                for (&pi, &member) in FAMILIES[self.family].iter().zip(&members) {
                    let s = member * scales[first + h];
                    let stage = &layout.stages[pi][h];
                    for bit in 0..23 {
                        let a = s * w[1 + 23 * side + bit];
                        coeff.add_open(stage.output[bit], &pair, s * w[1 + 23 * (side + 2) + bit]);
                        if h > 0 {
                            coeff.add_open(layout.stages[pi][h - 1].output[bit], &pair, a);
                        } else if (8..12).contains(&pi) {
                            if bit >= 13 {
                                for (c, &e) in pair.iter().enumerate() {
                                    let address = layout.raw[0] + 256 + 10 * ((pi - 8) * 256 + c) + bit - 13;
                                    coeff.span(address)[0] += a * e;
                                }
                            }
                        } else {
                            let (table, port, b, offset) = match pi {
                                0..4 => (RESPONSE, "zc", bit, 256 * pi),
                                4..8 => (ROUNDING, "r", bit, 256 * (pi - 4)),
                                12 if bit == 0 || bit >= 13 => {
                                    (SPARSE_CHALLENGE, "cur", usize::from(bit >= 13), 256 * 39)
                                }
                                _ => continue,
                            };
                            let t = &tables[table];
                            let form = &t.ports[port][b];
                            if form.bit {
                                *rhs += a * mu_sum;
                            }
                            for &column in &form.columns {
                                coeff.add_open(layout.columns[table][column - t.views] + offset, &pair, a);
                            }
                        }
                    }
                    if side == 0 {
                        for bit in 0..26 {
                            coeff.add_open(stage.aux[bit], &ord, s * w[93 + bit]);
                        }
                    }
                }
            }
        }
        (pos, coeff)
    }
}
