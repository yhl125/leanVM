//! Sparse-tap layers for the lattice subcircuits. A block holds 512 instances.
use self::kernels::{
    GROUP, MIXED, PACKS, SKIP, SLOTS, TERNARY, embed, extend_simd, fold_groups, mixed_points, slot,
};
use keccak_gkr::sparse::{Claim, dot, mu_at};
use keccak_gkr::sparse::{DIGIT_BITS, DIGITS, PART, PART_WORDS, PAYLOAD_BITS, Part, Quad, digit};
use keccak_gkr::sparse::{Element, PowerField, get, set};
use keccak_gkr::sparse::{PolyEval, add_mul, carry};
use keccak_gkr::{kernels, rmfe, witness::transpose64};
const BLOCK: usize = keccak_gkr::witness::BLOCK;
const BLOCK_WORDS: usize = BLOCK / 64;

mod coefficients {
    include!("../../../gkr/coefficients.rs");
}
mod layer_support {
    include!("../../../gkr/layer_support.rs");
}
mod shared_forms {
    include!("../../../gkr/shared_forms.rs");
}
use crate::common::to_scalar;
use fiat_shamir_prover::ProverState;
use layer_support::{Sums, bind, local_round, round_coefficients, ternary};
use primitives::field::{F192, F192Unreduced, gf2_64::mul_wide};
use primitives::multilinear::{eq_table, interp, poly_eval};
use shared_forms::SharedForms;
use std::mem::MaybeUninit;
use verifier::keccak::{PRODUCT_BITS, RMFE_PROJECT};
use verifier::{Transcript, sumcheck as sparse_sumcheck};

#[inline(always)]
fn add_mixed(acc: &mut [[u128; 3]; SLOTS], x: &[u32; SLOTS], y: &[u32; SLOTS], poly: &Element) {
    #[cfg(all(target_feature = "aes", target_arch = "aarch64"))]
    {
        use core::arch::aarch64::*;
        use primitives::field::gf2_64::aarch64::{pmull_hi_asm, pmull_lo_asm};
        const _: () = assert!(2 * MIXED <= SLOTS);
        // SAFETY: AES is enabled and the final two-lane load ends at 2 * MIXED.
        unsafe {
            // Each 32-by-32 product fits in the low lane for both weight multiplies.
            let weights = poly.map(|w| vdupq_n_u64(w));
            for i in (0..2 * MIXED).step_by(2) {
                let a = vmovl_u32(vld1_u32(x.as_ptr().add(i)));
                let b = vmovl_u32(vld1_u32(y.as_ptr().add(i)));
                for (h, product) in [pmull_lo_asm(a, b), pmull_hi_asm(a, b)]
                    .into_iter()
                    .enumerate()
                {
                    for k in 0..3 {
                        let v = vreinterpretq_u64_p128(acc[i + h][k]);
                        acc[i + h][k] =
                            vreinterpretq_p128_u64(veorq_u64(v, pmull_lo_asm(product, weights[k])));
                    }
                }
            }
        }
    }
    #[cfg(not(all(target_feature = "aes", target_arch = "aarch64")))]
    for i in 0..2 * MIXED {
        let product = mul_wide(x[i] as u64, y[i] as u64) as u64;
        for k in 0..3 {
            acc[i][k] ^= mul_wide(product, poly[k]);
        }
    }
}

type Bits = [u64; BLOCK_WORDS];

#[derive(Clone)]
struct Gate {
    taps: [Box<[u16]>; 3],
}

impl Gate {
    fn new(taps: [&[u16]; 3]) -> Self {
        Self {
            taps: taps.map(Box::from),
        }
    }

    fn form<T, const N: usize>(&self, inputs: &[[T; N]], k: usize) -> [T; N]
    where
        T: Copy + Default + std::ops::BitXorAssign,
    {
        let mut out = [T::default(); N];
        for &tap in &self.taps[k] {
            for (dst, src) in out.iter_mut().zip(inputs[tap as usize]) {
                *dst ^= src;
            }
        }
        out
    }
}

#[derive(Clone)]
struct Layer {
    prev_width: usize,
    products: usize,
    gates: Vec<Gate>,
}

mod family;
pub use family::Family;

fn log_width(width: usize) -> usize {
    width.next_power_of_two().ilog2() as usize
}

fn evaluate(bits: &[Bits], claim: &Claim) -> F192 {
    let width = claim.weights.len();
    let eq = eq_table(&claim.point);
    let mut bytes = [[F192::ZERO; 256]; 2];
    for (part, table) in bytes.iter_mut().enumerate() {
        for i in 1usize..256 {
            table[i] = table[i & (i - 1)] + claim.mu[8 * part + i.trailing_zeros() as usize];
        }
    }
    parallel::fold_reduce(
        bits.len() / width,
        || F192Unreduced::ZERO,
        |sum, block| {
            let mut positions = F192Unreduced::ZERO;
            for (pos, row) in bits[block * width..][..width].iter().enumerate() {
                let mut across = F192Unreduced::ZERO;
                for q in 0..PACKS {
                    let low = row[q / 4] >> (16 * (q % 4));
                    let value = bytes[0][low as u8 as usize] + bytes[1][(low >> 8) as u8 as usize];
                    across ^= eq[block * PACKS + q].mul_unreduced(value);
                }
                positions ^= across.reduce().mul_unreduced(claim.weights[pos]);
            }
            *sum ^= positions;
        },
        |a, b| a ^ b,
    )
    .reduce()
}

impl Layer {
    fn weights(&self, pos_eq: &[F192], beta: F192) -> Vec<F192> {
        let mut weights = vec![F192::ZERO; self.prev_width];
        let factors = [F192::ONE, beta, beta.square()];
        for (gate, &eq) in self.gates.iter().zip(pos_eq) {
            for (k, &factor) in factors.iter().enumerate() {
                let weight = eq * factor;
                for &src in &gate.taps[k] {
                    weights[src as usize] += weight;
                }
            }
        }
        weights
    }

    fn block<'a>(&self, prev: &'a [Bits], idx: usize) -> &'a [Bits] {
        let start = self.prev_width * idx;
        &prev[start..][..self.prev_width]
    }

    // When the preceding layer is narrow, aggregate the expanded monomials and
    // transpose z once. Only pack sums use this representation.
    fn pack_terms(&self, weights: &[F192]) -> Option<(Self, Vec<F192>)> {
        let n = self.prev_width;
        if n + if self.products == 0 {
            0
        } else {
            n * (n - 1) / 2
        } >= self.gates.len()
        {
            return None;
        }
        let mut quadratic = vec![F192::ZERO; if self.products == 0 { 0 } else { n * n }];
        let mut linear = vec![F192::ZERO; n];
        for (gate, &weight) in self.gates.iter().zip(weights) {
            for &z in &gate.taps[0] {
                linear[z as usize] += weight;
            }
            for &x in &gate.taps[1] {
                for &y in &gate.taps[2] {
                    let (a, b) = (x.min(y) as usize, x.max(y) as usize);
                    quadratic[a * n + b] += weight;
                }
            }
        }
        let mut gates = Vec::new();
        let mut weights = Vec::new();
        for (j, weight) in quadratic.into_iter().enumerate() {
            if weight != F192::ZERO {
                gates.push(Gate::new([&[][..], &[(j / n) as u16], &[(j % n) as u16]]));
                weights.push(weight);
            }
        }
        let products = gates.len();
        for (j, weight) in linear.into_iter().enumerate() {
            if weight != F192::ZERO {
                gates.push(Gate::new([&[j as u16], &[], &[]]));
                weights.push(weight);
            }
        }
        Some((
            Self {
                prev_width: n,
                products,
                gates,
            },
            weights,
        ))
    }

    fn skip(
        &self,
        prev: &[Bits],
        claim: &Claim,
        polys: &[Element],
        field: &PowerField,
        s: F192,
        binary: &[F192; GROUP],
    ) -> Vec<F192> {
        if self.products == 0 {
            let mut sums = vec![F192::ZERO; TERNARY];
            for (q, &value) in binary.iter().enumerate() {
                sums[ternary(q)] = value;
            }
            return sums;
        }
        let groups: Vec<_> = eq_table(&claim.point[SKIP..])
            .iter()
            .map(|&e| field.to_poly(e))
            .collect();
        let products = &self.gates[..self.products];
        let shared = SharedForms::new(products);
        let cofactors = shared.as_ref().and_then(|plan| plan.cofactors(polys));
        let mixed = parallel::map_reduce_with_state(
            groups.len() / 2,
            || {
                (
                    vec![[0u32; SLOTS]; shared.as_ref().map_or(0, |plan| plan.taps.len())],
                    [[0u128; 3]; SLOTS],
                )
            },
            || [[0u64; 7]; MIXED],
            |(cache, acc), total, task| {
                *acc = [[0; 3]; SLOTS];
                let inputs = self.block(prev, task);
                if let (Some(plan), Some(groups)) = (&shared, &cofactors) {
                    plan.add_cofactors(inputs, cache, groups, acc);
                } else if let Some(plan) = &shared {
                    plan.extend(inputs, cache);
                    for (&[a, b], poly) in plan.pairs.iter().zip(polys) {
                        add_mixed(acc, &cache[a], &cache[b], poly);
                    }
                } else {
                    // Embedding is XOR-linear. Both extensions overwrite every live slot.
                    let [mut x, mut y] = [[0; SLOTS]; 2];
                    for (gate, poly) in products.iter().zip(polys) {
                        kernels::embed_extend(&gate.form(inputs, 1), &mut x);
                        kernels::embed_extend(&gate.form(inputs, 2), &mut y);
                        add_mixed(acc, &x, &y, poly);
                    }
                }
                for (i, total) in total.iter_mut().enumerate() {
                    for half in 0..2 {
                        let term = carry::<3, 4>(&acc[slot(half, i)]);
                        add_mul(total, &term, &groups[2 * task + half]);
                    }
                }
            },
            |mut a, b| {
                for (a, b) in a.iter_mut().flatten().zip(b.into_iter().flatten()) {
                    *a ^= b;
                }
                a
            },
        );
        let eval = PolyEval::new(s, 56);
        let mut sums = vec![F192::ZERO; TERNARY];
        for (i, p) in mixed_points().into_iter().enumerate() {
            sums[p] = eval.eval(&mixed[i]);
        }
        for (q, &value) in binary.iter().enumerate() {
            sums[ternary(q)] = value;
        }
        sums
    }

    fn prove(&self, ps: &mut ProverState, prev: &[Bits], claim: &Claim) -> Claim {
        let terms = self.pack_terms(&claim.weights);
        let adjusted;
        let (pack_layer, pack_claim) = if let Some((layer, weights)) = terms.as_ref() {
            adjusted = Claim {
                weights: weights.clone(),
                ..claim.clone()
            };
            (layer, &adjusted)
        } else {
            (self, claim)
        };
        let per_pack = pack_layer.per_pack(prev, pack_claim);
        let eq = eq_table(&claim.point[..SKIP + 1]);
        let product: [F192; PRODUCT_BITS] =
            std::array::from_fn(|c| (0..PACKS).map(|q| eq[q] * per_pack[q][c]).sum());
        let s = {
            ps.add_scalars(&product);
            F192::from(verifier::keccak::layer_point(to_scalar(ps.sample())))
        };
        let mu = mu_at(s);
        let kappa = mu.iter().sum();
        let field = PowerField::new(s).unwrap();
        let mut value = poly_eval(&product, s);
        let mut point = Vec::with_capacity(claim.point.len());
        let polys: Vec<_> = pack_claim
            .weights
            .iter()
            .map(|&w| field.to_poly(w))
            .collect();
        let binary = std::array::from_fn(|q| {
            interp(
                poly_eval(&per_pack[q], s),
                poly_eval(&per_pack[q + GROUP], s),
                claim.point[SKIP],
            )
        });
        let mut sums = pack_layer.skip(prev, pack_claim, &polys, &field, s, &binary);
        for i in 0..SKIP {
            let mut h = [F192::ZERO; 3];
            for (b, &eq) in eq_table(&claim.point[i + 1..SKIP]).iter().enumerate() {
                for (d, h) in h.iter_mut().enumerate() {
                    *h += eq * sums[d + 3 * ternary(b)];
                }
            }
            let coeffs = [h[0], h[0] + h[1] + h[2], h[2]];
            let r = bind(ps, &coeffs, &mut value, &mut point);
            sums = sums
                .as_chunks::<3>()
                .0
                .iter()
                .map(|v| v[0] + r * (v[0] + v[1]) + (r.square() + r) * v[2])
                .collect();
        }

        let round = PackRound::new(pack_layer, &field, &polys, &pack_claim.weights, s, kappa);
        let words = 3 * round.width;
        let mut n_rows = prev.len() / self.prev_width * 2;
        let mut src = primitives::uninit_vec(n_rows * words);
        let mut dst = primitives::uninit_vec(n_rows / 2 * words);
        let fold = eq_table(&point);
        let fold = std::array::from_fn(|k| std::array::from_fn(|i| field.to_poly(fold[i])[k]));
        let (mut values, mut quad) = round.pass::<_>(
            n_rows,
            &mut src,
            &claim.point[SKIP + 1..],
            || [vec![0; 4 * round.width], vec![0; 4 * round.width]],
            |halves, row, idx| {
                // The first pass writes aligned groups of four rows. Each pack block supplies two.
                if idx % 2 == 0 {
                    for (j, bits) in self.block(prev, idx / 2).iter().enumerate() {
                        let pair = fold_groups(&embed(bits), &fold);
                        for (wide, part) in halves.iter_mut().zip(pair) {
                            let sum = carry::<3, 4>(&part);
                            for k in 0..4 {
                                wide[k * round.width + j] = sum[k];
                            }
                        }
                    }
                }
                field.reduce_row(row, &halves[idx % 2], round.width);
            },
        );

        let mut bound = Vec::with_capacity(2);
        for i in SKIP..claim.point.len() {
            let coeffs = round_coefficients(values.0, values.1, value, claim.point[i]);
            let r = bind(ps, &coeffs, &mut value, &mut point);
            bound.push(r);
            if let Some(next) = quad.take() {
                values = next.at(r);
                continue;
            }
            let eq: Vec<_> = eq_table(&bound).iter().map(|&x| field.to_poly(x)).collect();
            n_rows /= eq.len();
            (values, quad) = round.pass::<_>(
                n_rows,
                &mut dst,
                claim.point.get(i + 2..).unwrap_or(&[]),
                || (),
                |_, out, idx| {
                    let row = |b| {
                        let off = (idx * eq.len() + b) * words;
                        // SAFETY: The preceding pass initialized every row read here.
                        unsafe { src[off..][..words].assume_init_ref() }
                    };
                    if eq.len() == 2 {
                        field.fold_row(out, row(0), [(row(1), &eq[1])], round.width);
                    } else {
                        field.fold_row(
                            out,
                            row(0),
                            [(row(1), &eq[1]), (row(2), &eq[2]), (row(3), &eq[3])],
                            round.width,
                        );
                    }
                },
            );
            std::mem::swap(&mut src, &mut dst);
            bound.clear();
        }
        assert_eq!(n_rows, 1);
        // SAFETY: The last pass initialized this row.
        let row = unsafe { src[..words].assume_init_ref() };
        let inputs: Vec<Element> = (0..self.prev_width)
            .map(|j| get(row, round.width, j))
            .collect();
        let mut tables: Vec<_> = self
            .gates
            .iter()
            .zip(&claim.weights)
            .map(|(gate, &weight)| {
                let [z, x, y] = [0, 1, 2].map(|k| field.to_field(&gate.form(&inputs, k)));
                // The cubic kernel adds kappa to the second operand.
                [weight, z, x + kappa, y]
            })
            .collect();
        let local_vars = log_width(tables.len());
        let pad = [F192::ZERO, F192::ZERO, kappa, F192::ZERO];
        let mut local = Vec::with_capacity(local_vars);
        for _ in 0..local_vars {
            if !tables.len().is_multiple_of(2) {
                tables.push(pad);
            }
            let h = local_round(&tables, kappa);
            let r = {
                ps.add_round_poly(&h, false);
                ps.sample()
            };
            local.push(r);
            tables = tables
                .as_chunks::<2>()
                .0
                .iter()
                .map(|[lo, hi]| std::array::from_fn(|k| interp(lo[k], hi[k], r)))
                .collect();
        }
        let [_, z, x, y] = tables[0];
        let t = [z, x + kappa, y];
        let beta = {
            ps.add_scalars(&t);
            ps.sample()
        };
        self.reduce(t, mu, point, &local, beta)
    }

    fn reduce(
        &self,
        [z, x, y]: [F192; 3],
        mu: [F192; 16],
        point: Vec<F192>,
        local: &[F192],
        beta: F192,
    ) -> Claim {
        Claim {
            value: z + beta * (x + beta * y),
            mu,
            point,
            weights: self.weights(&eq_table(local), beta),
        }
    }

    fn verify(&self, ts: &mut Transcript<'_>, claim: &Claim) -> Result<Claim, String> {
        let err = |e: verifier::VerifierError| e.to_string();
        let product = ts.next_scalars(PRODUCT_BITS).map_err(err)?;
        let projected: F192 = product
            .iter()
            .enumerate()
            .map(|(c, &p)| {
                let w: F192 = claim
                    .mu
                    .iter()
                    .zip(RMFE_PROJECT)
                    .filter_map(|(&w, mask)| ((mask >> c) & 1 == 1).then_some(w))
                    .sum();
                w * F192::from(p)
            })
            .sum();
        if projected != claim.value {
            return Err("product polynomial projection mismatch".into());
        }

        let s = F192::from(verifier::keccak::layer_point(ts.sample()));
        let mu = mu_at(s);
        let kappa: F192 = mu.iter().sum();
        let p: Vec<_> = product.into_iter().map(F192::from).collect();
        let eqs: Vec<_> = claim.point.iter().map(|&r| Some(to_scalar(r))).collect();
        let (point, value) =
            sparse_sumcheck(ts, to_scalar(poly_eval(&p, s)), 3, &eqs).map_err(err)?;
        let (local, value) =
            sparse_sumcheck(ts, value, 4, &vec![None; log_width(self.gates.len())]).map_err(err)?;
        let local: Vec<_> = local.into_iter().map(F192::from).collect();
        let t: [F192; 3] = ts
            .next_scalars(3)
            .map_err(err)?
            .into_iter()
            .map(F192::from)
            .collect::<Vec<_>>()
            .try_into()
            .unwrap();
        let [z, x, y] = t;
        let weights = &eq_table(&local)[..self.gates.len()];
        if dot(weights, &claim.weights) * (kappa * z + x * y) != F192::from(value) {
            return Err("position sumcheck terminal mismatch".into());
        }

        let beta = F192::from(ts.sample());
        Ok(self.reduce(
            t,
            mu,
            point.into_iter().map(F192::from).collect(),
            &local,
            beta,
        ))
    }
}

type RowFactor<'a> = (usize, Vec<(&'a [u16], Element)>);

fn row_factors<'a>(gates: &'a [Gate], polys: &[Element]) -> Option<Vec<RowFactor<'a>>> {
    if gates.is_empty() {
        return None;
    }
    let plan = SharedForms::index_pairs(gates);
    plan.cofactors(polys)?
        .into_iter()
        .map(|(factor, partners)| {
            let &[col] = plan.taps[factor] else {
                return None;
            };
            let terms = partners
                .into_iter()
                .map(|(i, w)| (plan.taps[i], w))
                .collect();
            Some((col as usize, terms))
        })
        .collect()
}

// Values at rows 0, 2, 1 and the five slopes in the order consumed by Quad.
fn quad_values<const N: usize>([a, b, c, d]: [[u64; N]; 4]) -> [[u64; N]; 8] {
    let add = |x: [u64; N], y: [u64; N]| std::array::from_fn(|i| x[i] ^ y[i]);
    let (ac, bd) = (add(a, c), add(b, d));
    [a, add(a, b), c, add(c, d), b, ac, bd, add(ac, bd)]
}

/// Pack rows hold the previous level's folded positions. Apply the taps to these
/// cache-local rows so the wide output layer never becomes a dense field table.
struct PackRound<'a> {
    layer: &'a Layer,
    field: &'a PowerField,
    eval: PolyEval,
    width: usize,
    product_width: usize,
    factors: Option<Vec<RowFactor<'a>>>,
    weights: Vec<u64>,
    zero: Vec<u64>,
    sources: Vec<(usize, usize)>,
    linear: Vec<Element>,
}

impl<'a> PackRound<'a> {
    fn new(
        layer: &'a Layer,
        field: &'a PowerField,
        polys: &[Element],
        weights: &[F192],
        s: F192,
        kappa: F192,
    ) -> Self {
        let width = layer.prev_width.next_multiple_of(2);
        let factors = row_factors(&layer.gates[..layer.products], polys);
        let p = if factors.is_some() {
            0
        } else {
            layer.products.next_multiple_of(2)
        };
        let mut row = vec![0; 3 * p];
        for (j, w) in polys[..layer.products.min(p)].iter().enumerate() {
            set(&mut row, p, j, w);
        }
        let mut linear = vec![F192::ZERO; layer.prev_width];
        for (gate, w) in layer.gates.iter().zip(weights) {
            for &src in &gate.taps[0] {
                linear[src as usize] += *w;
            }
        }
        Self {
            layer,
            field,
            // A deferred triple product and the group weight occupy at most twelve limbs.
            eval: PolyEval::new(s, if factors.is_some() { 96 } else { 72 }),
            factors,
            width,
            product_width: p,
            weights: field.split_row(&row, p),
            zero: vec![0; 3 * p],
            sources: (0..p).step_by(2).map(|j| (j, j + p)).collect(),
            linear: linear
                .into_iter()
                .map(|w| field.to_poly(w * kappa))
                .collect(),
        }
    }

    fn add(&self, sums: &mut Sums, rows: [&[u64]; 4], eq: F192, operands: &mut [Vec<u64>; 4]) {
        let p = self.product_width;
        let mut terms = [[0; 6]; 8];
        let w = self.field.to_poly(eq);
        if let Some(factors) = &self.factors {
            let mut wide = [[0; 9]; 8];
            for (col, partners) in factors {
                let mut acc = [[0u128; 5]; 4];
                for &(taps, weight) in partners {
                    for (out, row) in acc.iter_mut().zip(rows) {
                        let mut x = [0; 3];
                        for &i in taps {
                            let v = get(row, self.width, i as usize);
                            for k in 0..3 {
                                x[k] ^= v[k];
                            }
                        }
                        for i in 0..3 {
                            for j in 0..3 {
                                out[i + j] ^= mul_wide(x[i], weight[j]);
                            }
                        }
                    }
                }
                let cofactor = quad_values(acc.map(|v| carry::<5, 6>(&v)));
                let common = quad_values(rows.map(|r| get(r, self.width, *col)));
                for i in 0..8 {
                    add_mul(&mut wide[i], &common[i], &cofactor[i]);
                }
            }
            for (sum, term) in sums.0.iter_mut().zip(&wide) {
                add_mul(sum, term, &w);
            }
        } else if p != 0 {
            for (row, operand) in rows.iter().zip(operands.iter_mut()) {
                for (j, gate) in self.layer.gates[..self.layer.products].iter().enumerate() {
                    for k in 0..2 {
                        let taps = &*gate.taps[k + 1];
                        let value = taps.iter().fold([0; 3], |mut acc, &t| {
                            for (v, x) in acc.iter_mut().zip(get(row, self.width, t as usize)) {
                                *v ^= x;
                            }
                            acc
                        });
                        set(operand, 2 * p, j + k * p, &value);
                    }
                }
            }
            terms = self.field.quad_sums_strided(
                &self.weights,
                &self.zero,
                operands.each_ref().map(Vec::as_slice),
                p,
                2 * p,
                2,
                &self.sources,
            );
        }
        for (r, slot) in [(0, 0), (2, 2), (1, 4)] {
            for (j, w) in self.linear.iter().enumerate() {
                add_mul(&mut terms[slot], &get(rows[r], self.width, j), w);
            }
        }
        for (sum, term) in sums.0.iter_mut().zip(&terms) {
            add_mul(sum, term, &w);
        }
    }

    fn pass<S: Send>(
        &self,
        n_rows: usize,
        dst: &mut [MaybeUninit<u64>],
        point: &[F192],
        scratch: impl Fn() -> S + Sync,
        write: impl Fn(&mut S, &mut [u64], usize) + Sync,
    ) -> ((F192, F192), Option<Quad>) {
        let group = n_rows.min(4);
        let words = 3 * self.width;
        let eq = eq_table(if group == 4 { &point[1..] } else { point });
        assert_eq!(eq.len(), n_rows / group);
        let dst = parallel::SendPtr(dst[..n_rows * words].as_mut_ptr());
        let sums = parallel::map_reduce_with_state(
            eq.len(),
            || {
                (
                    scratch(),
                    vec![0; group * words],
                    std::array::from_fn(|_| vec![0; 6 * self.product_width]),
                )
            },
            Sums::default,
            |(scratch, rows, operands), sums, task| {
                for (i, row) in rows.chunks_exact_mut(words).enumerate() {
                    write(scratch, row, task * group + i);
                }
                if group > 1 {
                    let row = |i| &rows[(i % group) * words..][..words];
                    self.add(sums, std::array::from_fn(row), eq[task], operands);
                }
                // SAFETY: Tasks own disjoint, in-bounds groups of rows.
                let storage = unsafe { dst.slice(task * group * words, group * words) };
                // SAFETY: this task owns the destination rows until the pass completes.
                unsafe { primitives::stream::Stream::new() }.copy(storage, rows);
            },
            Sums::merge,
        );
        let [f0, q01, f2, q23, right, q02, q13, q0123] = sums.0.map(|sum| self.eval.eval(&sum));
        if group < 4 {
            return ((f0, q01), None);
        }
        (
            (interp(f0, f2, point[0]), interp(q01, q23, point[0])),
            Some(Quad([f0, right, q01, q02, q13, q0123])),
        )
    }
}
