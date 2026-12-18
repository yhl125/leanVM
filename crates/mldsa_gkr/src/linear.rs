use crate::boundary::Boundary;
use crate::rows::Table;
use crate::stack::Layout;
use crate::{
    common::{fold_pair, to_scalar},
    row::Opening,
    wiring::{Coefficients, Sparse, Wiring},
};
use fiat_shamir_prover::ProverState as Ps;
use primitives::field::F192;
use primitives::{field::F64, multilinear::eq_table_serial};
use verifier::{Digest, Transcript, VerifierError, sumcheck};

pub struct Claims<'a> {
    pub n: usize,
    pub p: usize,
    pub tables: &'a [Table],
    pub layout: &'a Layout,
    pub d: Digest,
    pub opens: &'a [Opening],
    pub boundary: &'a [Boundary],
    pub inst: &'a [F192],
    pub out: &'a [F192],
}
impl Claims<'_> {
    fn wiring<C: Coefficients>(&self, t: &[F192], pos: &[F192], theta: F192) -> Wiring<C> {
        Wiring::new(
            self.n,
            self.p,
            self.tables,
            self.layout,
            self.d,
            self.opens,
            self.boundary,
            self.inst,
            self.out,
            t,
            pos,
            theta,
        )
    }
}

mod packed;

struct Bits {
    bytes: Vec<[F192; 256]>,
}
impl Bits {
    fn new(point: &[F192]) -> Self {
        let eq = eq_table_serial(point);
        let bytes = eq
            .chunks(8)
            .map(|e| {
                let mut lut = [F192::ZERO; 256];
                for v in 1usize..256 {
                    let k = v.trailing_zeros() as usize;
                    lut[v] = lut[v & (v - 1)] + e.get(k).copied().unwrap_or(F192::ZERO);
                }
                lut
            })
            .collect();
        Self { bytes }
    }
    #[inline]
    fn get(&self, mut x: u64) -> F192 {
        let mut v = F192::ZERO;
        for byte in &self.bytes {
            v += byte[x as u8 as usize];
            x >>= 8;
        }
        v
    }
}

fn round(ps: &mut Ps, claim: F192, c0: F192, quadratic: F192) -> (F192, F192) {
    ps.add_round_poly(&[c0, F192::ZERO, quadratic], false);
    let r = ps.sample();
    (r, c0 + r * (claim + quadratic + r * quadratic))
}

pub fn prove(ps: &mut Ps, c: &Claims, stack: &[F64]) -> (Vec<F192>, Vec<F192>) {
    let tau = ps.sample_vec(20);
    let pos = ps.sample_vec(c.p.ilog2() as usize);
    let theta = ps.sample();
    let wiring = c.wiring(&tau, &pos, theta);
    let bound = packed::bit_rounds(ps, wiring, stack);
    let (ra, slices, _) = packed::finish(ps, stack, bound);
    (ra, slices)
}

pub fn read(tr: &mut Transcript, c: &Claims, check_wiring: bool) -> Result<(Vec<F192>, Vec<F192>), VerifierError> {
    let pbits = c.p.ilog2() as usize;
    let tau = tr.samples(20).into_iter().map(F192::from).collect::<Vec<_>>();
    let pos = tr.samples(pbits).into_iter().map(F192::from).collect::<Vec<_>>();
    let theta = F192::from(tr.sample());
    let wiring = check_wiring.then(|| c.wiring::<Sparse>(&tau, &pos, theta));
    // The initial claim affects the reconstructed polynomial but never the transcript samples.
    let rhs = wiring.as_ref().map_or(F192::ZERO, |wiring| wiring.rhs);
    let (r, claim) = sumcheck(tr, to_scalar(rhs), 3, &vec![None; 22 + pbits])?;
    let r: Vec<_> = r.into_iter().map(F192::from).collect();
    let (z, a) = r.split_at(6);
    let evaluation = wiring.map(|wiring| {
        let ez = eq_table_serial(z);
        let value = wiring.evaluate(pbits, a, &ez);
        #[cfg(test)]
        {
            let dense = c.wiring::<Vec<F192>>(&tau, &pos, theta);
            assert_eq!(rhs, dense.rhs);
            assert_eq!(value, dense.evaluate(pbits, a, &ez));
        }
        (ez, value)
    });
    let slices = tr.next_scalars(64)?.into_iter().map(F192::from).collect::<Vec<_>>();
    if let Some((ez, value)) = evaluation {
        let b: F192 = ez.iter().zip(&slices).map(|(&x, &y)| x * y).sum();
        if value * b != F192::from(claim) {
            return Err(VerifierError::KeccakInputOpening);
        }
    }
    Ok((a.to_vec(), slices))
}

impl<C: Coefficients> Wiring<C> {
    fn evaluate(self, pbits: usize, a: &[F192], ez: &[F192]) -> F192 {
        let positions = eq_table_serial(&a[..pbits]);
        let wd = eq_table_serial(&a[pbits..]);
        let mut terms = self.gadgets;
        terms.push((self.position, self.family));
        terms.push((self.row_y, self.opens));
        let mut value = F192::ZERO;
        for (pos, coeff) in terms {
            let sig: F192 = positions.iter().zip(pos).map(|(&a, b)| a * b).sum();
            let at: F192 = coeff
                .words()
                .map(|(word, bits)| wd[word] * bits.iter().zip(ez).map(|(&v, &w)| v * w).sum::<F192>())
                .sum();
            value += sig * at;
        }
        let wb: F192 = ez.iter().enumerate().map(|(i, &v)| v * F192::new(1 << i, 0, 0)).sum();
        for (w, words) in positions.into_iter().zip(self.words) {
            let sum: F192 = words.into_iter().map(|(i, v)| wd[i] * v).sum();
            value += w * wb * sum;
        }
        value
    }
}

#[cfg(test)]
#[test]
fn packed_linear_matches_dense_products_in_every_round() {
    use std::collections::HashMap;
    let field = |i: usize| {
        F192::new(
            (i as u64 + 7).wrapping_mul(0xa0761d6478bd642f),
            (i as u64 + 9).wrapping_mul(0xe7037ed1a0b428db),
            (i as u64 + 11).wrapping_mul(0xeb44accab455d165),
        )
    };
    for (p, count) in [(16, 8), (32, 16), (64, 4)] {
        let stack: Vec<_> = (0..p * count)
            .map(|i| F64(field(i).c0.rotate_left((i % 47) as u32)))
            .collect();
        let mut dense = vec![[F192::ZERO, F192::ZERO]; 64 * stack.len()];
        let mut components = Vec::new();
        for k in 0..6 {
            let pos: Vec<_> = (0..p).map(|i| field(27 * i + k)).collect();
            let mut coeff = Sparse::empty();
            for o in 0..count * 64 {
                if (o + 3 * k) % 7 > 2 {
                    continue;
                }
                let v = field(37 * o + k);
                coeff.span(o)[0] = v;
                for (i, &s) in pos.iter().enumerate() {
                    dense[(o / 64 * p + i) * 64 + o % 64][0] += s * v;
                }
            }
            components.push((pos, coeff));
        }
        let mut words = vec![HashMap::new(); p];
        for (i, map) in words.iter_mut().enumerate() {
            for wd in 0..count {
                let a = i + p * wd;
                let w = if (i + wd) % 3 != 0 { field(11 * a) } else { F192::ZERO };
                if w != F192::ZERO {
                    map.insert(wd, w);
                }
                for bit in 0..64 {
                    dense[64 * a + bit][0] += w * F192::new(1 << bit, 0, 0);
                    dense[64 * a + bit][1] = crate::common::field_from_usize(((stack[a].0 >> bit) & 1) as usize);
                }
            }
        }
        let rhs = dense.iter().map(|&[a, b]| a * b).sum();
        let (row_y, opens) = components.pop().unwrap();
        let (position, family) = components.pop().unwrap();
        let wiring = Wiring {
            gadgets: components,
            position,
            family,
            row_y,
            opens,
            words,
            rhs,
        };
        let seed = [7, 31, 19, 3];
        let mut ps = Ps::new(seed, [0; 4]);
        let bound = packed::bit_rounds(&mut ps, wiring, &stack);
        let (addr, slices, terminal) = packed::finish(&mut ps, &stack, bound);
        let mut direct = Ps::new(seed, [0; 4]);
        let mut point = vec![];
        while dense.len() > 1 {
            let mut coefficients = [F192::ZERO; 3];
            for pair in dense.chunks_exact(2) {
                let [a, b] = pair[0];
                let [c, d] = pair[1];
                coefficients[0] += a * b;
                coefficients[2] += (a + c) * (b + d);
            }
            direct.add_round_poly(&coefficients, false);
            let r = direct.sample();
            for k in 0..dense.len() / 2 {
                dense[k] = std::array::from_fn(|j| fold_pair(dense[2 * k][j], dense[2 * k + 1][j], r));
            }
            dense.truncate(dense.len() / 2);
            point.push(r);
        }
        assert_eq!(terminal, dense[0][0] * dense[0][1]);
        assert_eq!(addr, &point[6..]);
        let basis = eq_table_serial(&addr);
        let expected = (0..64)
            .map(|bit| {
                stack
                    .iter()
                    .zip(&basis)
                    .filter_map(|(v, &w)| ((v.0 >> bit) & 1 == 1).then_some(w))
                    .sum()
            })
            .collect::<Vec<_>>();
        assert_eq!(slices, expected);
        direct.add_scalars(&expected);
        assert_eq!(ps.into_proof(), direct.into_proof());
    }
}
