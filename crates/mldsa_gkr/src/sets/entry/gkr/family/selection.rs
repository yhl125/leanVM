use super::super::{
    Bits, Claim, F192, F192Unreduced, PACKS, ProverState, Transcript, bind, eq_table, interp,
    sparse_sumcheck, to_scalar,
};
use super::BlockWeights;

pub(super) const SELECT: usize = 3;
const SLOT_BITS: usize = 10;
const SLOTS_PER_TRANSFORM: usize = 1 << SLOT_BITS;

pub(super) struct Direction {
    pub(super) order: &'static [u32; 255],
    pub(super) slots: &'static [u8; SLOTS_PER_TRANSFORM],
    pub(super) columns: &'static [([u64; 4], &'static [[u16; 2]])],
}

pub(super) struct Selection {
    pub(super) direction: &'static Direction,
    pub(super) signature_bits: usize,
    pub(super) member_bits: usize,
    pub(super) fixed: &'static [[u16; 2]],
}

impl Selection {
    fn slot_point<'a>(&self, point: &'a [F192]) -> &'a [F192] {
        let first = self.signature_bits - 4;
        &point[first..first + SLOT_BITS]
    }

    fn handoff(&self, claim: &Claim, u: &[F192], weights: Vec<F192>, value: F192) -> Claim {
        let mut point = claim.point.clone();
        let first = self.signature_bits - 4;
        point[first..first + SLOT_BITS].copy_from_slice(u);
        Claim {
            value,
            mu: claim.mu,
            point,
            weights,
        }
    }

    fn contract(&self, prev: &[Bits], claim: &Claim, width: usize) -> Vec<Vec<F192>> {
        let hi = self.signature_bits - 4;
        let other = [&claim.point[..hi], &claim.point[hi + SLOT_BITS..]].concat();
        let pack_bits = PACKS.ilog2() as usize;
        if hi >= pack_bits {
            let blocks = 1 << (hi - pack_bits);
            let weights = BlockWeights::new(&claim.mu, &other[..pack_bits]);
            let outer = eq_table(&other[pack_bits..]);
            return parallel::map_collect(SLOTS_PER_TRANSFORM, |slot| {
                let mut sums = vec![F192Unreduced::ZERO; width];
                for (group, &weight) in outer.iter().enumerate() {
                    let member = group / blocks;
                    let block = (member * SLOTS_PER_TRANSFORM + slot) * blocks + group % blocks;
                    for (sum, bits) in sums.iter_mut().zip(&prev[block * width..][..width]) {
                        *sum ^= weight.mul_unreduced(weights.dot(bits));
                    }
                }
                sums.into_iter().map(F192Unreduced::reduce).collect()
            });
        }
        let eq = eq_table(&other);
        let mut bytes = [[F192::ZERO; 256]; 2];
        for (half, table) in bytes.iter_mut().enumerate() {
            for j in 1usize..256 {
                table[j] = table[j & (j - 1)] + claim.mu[half * 8 + j.trailing_zeros() as usize];
            }
        }
        let groups = 1usize << hi;
        let mut v = vec![Vec::new(); SLOTS_PER_TRANSFORM];
        parallel::for_each_mut(&mut v, |slot, row| {
            let mut sums = vec![F192Unreduced::ZERO; width];
            for member in 0..1 << self.member_bits {
                let first = (member * SLOTS_PER_TRANSFORM + slot) * groups;
                for sig_high in 0..groups {
                    let pack = first + sig_high;
                    let offset = (pack / PACKS) * width;
                    let word = (pack % PACKS) / 4;
                    let shift = 16 * (pack % 4);
                    let w = eq[member * groups + sig_high];
                    for (bits, sum) in prev[offset..offset + width].iter().zip(&mut sums) {
                        let lanes = bits[word] >> shift;
                        let x =
                            bytes[0][lanes as u8 as usize] + bytes[1][(lanes >> 8) as u8 as usize];
                        *sum ^= w.mul_unreduced(x);
                    }
                }
            }
            *row = sums.into_iter().map(|s| s.reduce()).collect();
        });
        v
    }

    pub(super) fn prove(
        &self,
        ps: &mut ProverState,
        prev: &[Bits],
        claim: &Claim,
        width: usize,
    ) -> Claim {
        let mut by_zeta = vec![vec![F192::ZERO; width]; self.direction.order.len()];
        for (i, row) in by_zeta.iter_mut().enumerate() {
            for &[p, m] in self.fixed {
                row[m as usize] += claim.weights[p as usize];
            }
            for &(mask, taps) in self.direction.columns {
                if mask[i / 64] >> (i % 64) & 1 != 0 {
                    for &[p, m] in taps {
                        row[m as usize] += claim.weights[p as usize];
                    }
                }
            }
        }
        let mut w: Vec<_> = self
            .direction
            .slots
            .iter()
            .map(|&i| by_zeta[i as usize].clone())
            .collect();
        let mut v = self.contract(prev, claim, width);
        let old = self.slot_point(&claim.point);
        let mut value = claim.value;
        let mut u = Vec::with_capacity(SLOT_BITS);
        for (j, &r) in old.iter().enumerate() {
            let eq = eq_table(&old[j + 1..]);
            let (linear, quad) = parallel::map_reduce(
                eq.len(),
                || (F192::ZERO, F192::ZERO),
                |i| {
                    let (wp, vp) = (&w[2 * i..], &v[2 * i..]);
                    let (mut l, mut q) = (F192Unreduced::ZERO, F192Unreduced::ZERO);
                    for m in 0..width {
                        let dw = wp[0][m] + wp[1][m];
                        let dv = vp[0][m] + vp[1][m];
                        l ^= wp[0][m].mul_unreduced(dv) ^ dw.mul_unreduced(vp[0][m]);
                        q ^= dw.mul_unreduced(dv);
                    }
                    (eq[i] * l.reduce(), eq[i] * q.reduce())
                },
                |a, b| (a.0 + b.0, a.1 + b.1),
            );
            let coeffs = [value + r * (linear + quad), linear, quad];
            let challenge = bind(ps, &coeffs, &mut value, &mut u);
            let fold = |rows: &[Vec<F192>]| {
                parallel::map_collect(rows.len() / 2, |i| {
                    let pair = &rows[2 * i..];
                    pair[0]
                        .iter()
                        .zip(&pair[1])
                        .map(|(&a, &b)| interp(a, b, challenge))
                        .collect()
                })
            };
            w = fold(&w);
            if j + 1 < SLOT_BITS {
                v = fold(&v);
            }
        }
        self.handoff(claim, &u, w.pop().unwrap(), value)
    }

    pub(super) fn verify(
        &self,
        ts: &mut Transcript<'_>,
        claim: &Claim,
        width: usize,
    ) -> Result<Claim, String> {
        let eqs: Vec<_> = self
            .slot_point(&claim.point)
            .iter()
            .map(|&r| Some(to_scalar(r)))
            .collect();
        let (u, value) =
            sparse_sumcheck(ts, to_scalar(claim.value), 3, &eqs).map_err(|e| e.to_string())?;
        let u: Vec<_> = u.into_iter().map(F192::from).collect();
        let mut bins = [F192::ZERO; 256];
        for (slot, eq) in eq_table(&u).into_iter().enumerate() {
            let index = self.direction.slots[slot] as usize;
            bins[index] += eq;
        }
        let mut subsets = [[F192::ZERO; 16]; 64];
        for (bins, sums) in bins.chunks_exact(4).zip(&mut subsets) {
            for mask in 1usize..16 {
                sums[mask] = sums[mask & (mask - 1)] + bins[mask.trailing_zeros() as usize];
            }
        }
        let mut weights = vec![F192::ZERO; width];
        for &[p, m] in self.fixed {
            weights[m as usize] += claim.weights[p as usize];
        }
        for &(mask, taps) in self.direction.columns {
            let mut coeff = F192::ZERO;
            for (i, sums) in subsets.iter().enumerate() {
                let nibble = (mask[i / 16] >> (4 * (i % 16))) & 15;
                coeff += sums[nibble as usize];
            }
            for &[p, m] in taps {
                weights[m as usize] += claim.weights[p as usize] * coeff;
            }
        }
        Ok(self.handoff(claim, &u, weights, F192::from(value)))
    }
}
