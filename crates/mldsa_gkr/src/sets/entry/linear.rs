use crate::boundary::Boundary;
use crate::{
    common::{fold_pair, to_scalar},
    row::Opening,
    wiring::{Coefficients, Sparse, Wiring},
};
use crate::{
    kernels::family::LOGS,
    set_linear::{Bit, Map, Part, Word},
    sets::Set,
};
use fiat_shamir_prover::ProverState as Ps;
use primitives::field::F192;
use primitives::{field::F64, multilinear::eq_table_serial};
use std::collections::HashMap;
use verifier::{Digest, Transcript, VerifierError, sumcheck};

pub struct Claims<'a> {
    pub n: usize,
    pub p: usize,
    pub set: Set,
    pub map: &'a Map<'a>,
    pub d: Digest,
    pub opens: &'a [Opening],
    pub boundary: &'a [Boundary],
    pub inst: &'a [F192],
    pub out: &'a [F192],
}
mod packed {
    include!("../../linear/packed.rs");
}

fn sparse(fill: impl FnOnce(&mut dyn FnMut(usize, F192))) -> Sparse {
    let mut result = Sparse::empty();
    let mut offsets = vec![usize::MAX; 1 << 17];
    fill(&mut |address, weight| {
        let id = address / 64;
        let offset = &mut offsets[id];
        if *offset == usize::MAX {
            *offset = result.values.len();
            result.ids.push(id);
            result.values.resize(*offset + 64, F192::ZERO);
        }
        result.values[*offset + address % 64] += weight;
    });
    result
}
impl Claims<'_> {
    fn wiring(&self, t: &[F192], pos: &[F192], theta: F192) -> Wiring<Sparse> {
        let pf = super::profile(self.set);
        assert_eq!(pf.items, 45 + self.opens.len() + 25);
        let scales = primitives::field::powers(theta, pf.items);
        let position = eq_table_serial(pos);
        let mut rhs = F192::ZERO;
        let family = sparse(|add| {
            let mut prev = usize::MAX;
            let mut weights = vec![];
            self.map.incidences(|id, ix, term| {
                if prev != id {
                    weights = eq_table_serial(&t[..pf.dims[id]]);
                    prev = id;
                }
                let w = weights[ix] * scales[id];
                match term {
                    Bit::Address(a) => add(a, w),
                    Bit::Public(true) => rhs += w,
                    Bit::Public(false) => (),
                }
            });
        });
        let row_y = eq_table_serial(&self.opens[0].y);
        let opens = sparse(|add| {
            let mut points = HashMap::new();
            for (o, &w) in self.opens.iter().zip(&scales[45..]) {
                rhs += w * o.value;
                let eq = points.entry(&o.x).or_insert_with(|| eq_table_serial(&o.x));
                for (i, &v) in eq.iter().enumerate() {
                    add(o.base + i, w * v)
                }
            }
        });
        let mut gadgets = Vec::new();
        for b in self.boundary {
            let hi = pos.len() - 4;
            let local = &b.point[hi..];
            let positions = eq_table_serial(&b.point[..hi])
                .into_iter()
                .flat_map(|v| b.mu.map(|m| m * v))
                .collect();
            let sum: F192 = b.mu.iter().copied().sum();
            let first = 45 + self.opens.len() + 8 * b.family;
            for (i, &target) in b.targets.iter().enumerate() {
                rhs += scales[first + i] * target;
            }
            let eq = if b.family == 3 {
                eq_table_serial(local)
            } else {
                eq_table_serial(&[&local[..7], &local[10..]].concat())
            };
            let coeff = sparse(|add| {
                for row in 0..1 << LOGS[b.family] {
                    let (stage, index) = if b.family == 3 {
                        (0, row)
                    } else {
                        (row / 128 % 8, row % 128 + 128 * (row / 1024))
                    };
                    let w = scales[first + stage] * eq[index];
                    self.map.inputs(b.family, row, |col, term| {
                        let a = w * b.weights[col];
                        match term {
                            Bit::Address(i) => add(i, a),
                            Bit::Public(true) => rhs += sum * a,
                            Bit::Public(false) => (),
                        }
                    });
                }
            });
            gadgets.push((positions, coeff));
        }
        let mut words = vec![HashMap::new(); self.p];
        let heads = eq_table_serial(&t[..pf.dims[17]]);
        let digest = eq_table_serial(&t[..pf.dims[18]]);
        let (ip, slots) = self.inst.split_at(pos.len());
        let slots = eq_table_serial(slots);
        let mut templates = [HashMap::new(), HashMap::new()];
        // Each position equality table sums to one, so local constants enter rhs once.
        self.map.word_part(self.n, 0, Part::Template, |ix, term| {
            let (table, w) = if ix < 2048 {
                (0, scales[17] * heads[ix])
            } else {
                (1, scales[19 + ix % 32] * slots[(ix - 2048) / 32])
            };
            match term {
                Word::Address { position, word } => {
                    debug_assert_eq!(position, 0);
                    *templates[table].entry(word).or_insert(F192::ZERO) += w;
                }
                Word::Public(v) => rhs += w * F192::new(v, 0, 0),
            }
        });
        for (weights, template) in [position.clone(), eq_table_serial(ip)]
            .into_iter()
            .zip(templates)
        {
            let coeff = sparse(|add| {
                for (word, weight) in template {
                    for bit in 0..64 {
                        add(64 * word + bit, weight * F192::new(1 << bit, 0, 0));
                    }
                }
            });
            gadgets.push((weights, coeff));
        }
        for (i, &weight) in position.iter().enumerate() {
            self.map.word_part(self.n, i, Part::Position, |ix, term| {
                let w = scales[17] * weight * heads[ix];
                match term {
                    Word::Address { position, word } => {
                        *words[position].entry(word).or_insert(F192::ZERO) += w
                    }
                    Word::Public(v) => rhs += w * F192::new(v, 0, 0),
                }
            });
        }
        for (l, word) in self.map.digest_words().into_iter().enumerate() {
            let w = scales[18] * position[0] * digest[l];
            *words[0].entry(word).or_insert(F192::ZERO) += w;
            rhs += w * F192::new(self.d.words()[l], 0, 0);
        }
        for (l, &v) in self.out.iter().enumerate() {
            rhs += scales[19 + l] * v;
        }
        Wiring {
            family,
            opens,
            position,
            row_y,
            words,
            gadgets,
            rhs,
        }
    }
}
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

pub fn read(
    tr: &mut Transcript,
    c: &Claims,
    check_wiring: bool,
) -> Result<(Vec<F192>, Vec<F192>), VerifierError> {
    let pbits = c.p.ilog2() as usize;
    let tau = tr
        .samples(20)
        .into_iter()
        .map(F192::from)
        .collect::<Vec<_>>();
    let pos = tr
        .samples(pbits)
        .into_iter()
        .map(F192::from)
        .collect::<Vec<_>>();
    let theta = F192::from(tr.sample());
    let wiring = check_wiring.then(|| c.wiring(&tau, &pos, theta));
    // The initial claim affects the reconstructed polynomial but never the transcript samples.
    let rhs = wiring.as_ref().map_or(F192::ZERO, |wiring| wiring.rhs);
    let (r, claim) = sumcheck(tr, to_scalar(rhs), 3, &vec![None; 23 + pbits])?;
    let r: Vec<_> = r.into_iter().map(F192::from).collect();
    let (z, a) = r.split_at(6);
    let evaluation = wiring.map(|wiring| {
        let ez = eq_table_serial(z);
        let value = evaluate(wiring, pbits, a, &ez);
        (ez, value)
    });
    let slices = tr
        .next_scalars(64)?
        .into_iter()
        .map(F192::from)
        .collect::<Vec<_>>();
    if let Some((ez, value)) = evaluation {
        let b: F192 = ez.iter().zip(&slices).map(|(&x, &y)| x * y).sum();
        if value * b != F192::from(claim) {
            return Err(VerifierError::KeccakInputOpening);
        }
    }
    Ok((a.to_vec(), slices))
}

fn evaluate(wiring: Wiring<Sparse>, pbits: usize, a: &[F192], ez: &[F192]) -> F192 {
    let positions = eq_table_serial(&a[..pbits]);
    let wd = eq_table_serial(&a[pbits..]);
    let mut terms = wiring.gadgets;
    terms.push((wiring.position, wiring.family));
    terms.push((wiring.row_y, wiring.opens));
    let mut value = F192::ZERO;
    for (pos, coeff) in terms {
        let sig: F192 = positions.iter().zip(pos).map(|(&a, b)| a * b).sum();
        let at: F192 = coeff
            .words()
            .map(|(word, bits)| wd[word] * bits.iter().zip(ez).map(|(&v, &w)| v * w).sum::<F192>())
            .sum();
        value += sig * at;
    }
    let wb: F192 = ez
        .iter()
        .enumerate()
        .map(|(i, &v)| v * F192::new(1 << i, 0, 0))
        .sum();
    for (w, words) in positions.into_iter().zip(wiring.words) {
        let sum: F192 = words.into_iter().map(|(i, v)| wd[i] * v).sum();
        value += w * wb * sum;
    }
    value
}
