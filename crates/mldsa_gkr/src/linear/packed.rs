//! For the six z rounds, contract Boolean B over positions before field folding.
//! Keep separate factors for family, OPEN and word weights. All later rounds
//! use the original address order and the actual z-bound B.
use super::*;
use crate::common::transpose_bits;
use crate::wiring::Sparse;
use keccak_gkr::sparse::dot;
use primitives::field::F192Unreduced;
use std::collections::HashMap;

const WORD_TILE: usize = 16;
const WEIGHT_TILE: usize = 4;
const ACC_ZERO: F192Unreduced = F192Unreduced::ZERO;

#[inline(always)]
fn add_weight_block<const N: usize>(first: bool, rows: &[[F64; 8]; N], maps: &[[F192; 256]; N], sum: &mut [F192; 64]) {
    let columns = rows.map(|row| transpose_bits(row.map(|w| w.0)));
    for (column, out) in sum.as_chunks_mut::<8>().0.iter_mut().enumerate() {
        let mut values = if first { [F192::ZERO; 8] } else { *out };
        for (map, words) in maps.iter().zip(&columns) {
            let masks = words[column];
            if masks != 0 {
                for (dst, mask) in values.iter_mut().zip(masks.to_le_bytes()) {
                    *dst += map[mask as usize];
                }
            }
        }
        *out = values;
    }
}

fn weighted_bits(positions: &[F192], stack: &[F64], sums: &mut [[F192; 64]], word_id: impl Fn(usize) -> usize + Sync) {
    let p = positions.len();
    let maps: Vec<_> = positions.chunks_exact(8).map(crate::row::byte_sums).collect();
    parallel::chunks_mut(sums, WORD_TILE, |tile, words| {
        let start = tile * WORD_TILE;
        for (block, maps) in maps.chunks(WEIGHT_TILE).enumerate() {
            let offset = block * WEIGHT_TILE * 8;
            for (j, sum) in words.iter_mut().enumerate() {
                let base = word_id(start + j) * p + offset;
                let rows = stack[base..base + maps.len() * 8].as_chunks::<8>().0;
                match maps.len() {
                    1 => add_weight_block::<1>(block == 0, rows.try_into().unwrap(), maps.try_into().unwrap(), sum),
                    2 => add_weight_block::<2>(block == 0, rows.try_into().unwrap(), maps.try_into().unwrap(), sum),
                    _ => add_weight_block::<WEIGHT_TILE>(
                        block == 0,
                        rows.try_into().unwrap(),
                        maps.try_into().unwrap(),
                        sum,
                    ),
                }
            }
        }
    });
}

struct Component {
    ids: Vec<usize>,
    coef: Vec<F192>,
    bits: Vec<F192>,
}

impl Component {
    fn new(sparse: Sparse, positions: &[F192], stack: &[F64], compact: bool, workspace_words: usize) -> Self {
        let p = positions.len();
        assert!(p >= 8 && p.is_power_of_two());
        let Sparse { ids, values: coef, .. } = sparse;
        if compact {
            let mut bits = parallel::map_collect(workspace_words.max(ids.len()), |_| [F192::ZERO; 64]);
            weighted_bits(positions, stack, &mut bits[..ids.len()], |i| ids[i]);
            return Self {
                ids,
                coef,
                bits: bits.into_flattened(),
            };
        }
        let maps: Vec<_> = positions.chunks_exact(8).map(crate::row::byte_sums).collect();
        let bits = parallel::map_collect(ids.len(), |i| {
            let base = ids[i] * p;
            let mut sums = [F192::ZERO; 64];
            for (words, map) in stack[base..base + p].chunks_exact(8).zip(&maps) {
                let columns = transpose_bits(std::array::from_fn(|k| words[k].0));
                for (out, column) in sums.chunks_exact_mut(8).zip(columns) {
                    for (dst, mask) in out.iter_mut().zip(column.to_le_bytes()) {
                        *dst += map[mask as usize];
                    }
                }
            }
            sums
        })
        .into_flattened();
        Self { ids, coef, bits }
    }

    fn words(&self, count: usize, last: Option<F192>) -> Vec<F192> {
        let mut out = vec![F192::ZERO; count];
        if let Some(r) = last {
            for (ids, tile) in self.ids.chunks(64).zip(self.coef.chunks(64 * 64)) {
                for (&id, pair) in ids.iter().zip(tile.chunks_exact(2)) {
                    out[id] = fold_pair(pair[0], pair[1], r);
                }
            }
        } else {
            for (&id, &v) in self.ids.iter().zip(&self.coef) {
                out[id] = v;
            }
        }
        out
    }

    fn fold_and_dot(&mut self, width: usize, prior: Option<F192>) -> (F192, F192) {
        let [c0, quadratic] = parallel::map_reduce_chunks_mut(
            [&mut self.coef, &mut self.bits],
            [64 * 64; 2],
            || (),
            || [ACC_ZERO; 2],
            |(), acc, _, [coef, bits]| {
                let len = coef.len() / 64 * width;
                if let Some(r) = prior {
                    for k in 0..len {
                        coef[k] = fold_pair(coef[2 * k], coef[2 * k + 1], r);
                        bits[k] = fold_pair(bits[2 * k], bits[2 * k + 1], r);
                    }
                }
                for k in (0..len).step_by(2) {
                    acc[0] ^= coef[k].mul_unreduced(bits[k]);
                    acc[1] ^= (coef[k] + coef[k + 1]).mul_unreduced(bits[k] + bits[k + 1]);
                }
            },
            |a, b| [a[0] ^ b[0], a[1] ^ b[1]],
        )
        .map(F192Unreduced::reduce);
        (c0, quadratic)
    }
}

fn word_bits(words: &[HashMap<usize, F192>], stack: &[F64]) -> Component {
    let p = words.len();
    let bits = parallel::map_reduce(
        p,
        || [F192::ZERO; 64],
        |pos| {
            let mut sums = [F192::ZERO; 64];
            for (&word, &weight) in &words[pos] {
                let mut mask = stack[word * p + pos].0;
                while mask != 0 {
                    sums[mask.trailing_zeros() as usize] += weight;
                    mask &= mask - 1;
                }
            }
            sums
        },
        |a, b| std::array::from_fn(|i| a[i] + b[i]),
    );
    Component {
        ids: vec![0],
        coef: (0..64).map(|i| F192::new(1 << i, 0, 0)).collect(),
        bits: bits.to_vec(),
    }
}

pub(super) struct Bound {
    rz: Vec<F192>,
    claim: F192,
    parts: Vec<(Vec<F192>, Vec<F192>)>,
    sum_workspace: Vec<F192>,
    basis: F192,
    words: Vec<HashMap<usize, F192>>,
}

pub(super) fn bit_rounds(ps: &mut Ps, wiring: Wiring<Sparse>, stack: &[F64]) -> Bound {
    let count = stack.len() / wiring.position.len();
    let mut data = wiring.gadgets;
    data.push((wiring.position, wiring.family));
    data.push((wiring.row_y, wiring.opens));
    let mut positions = Vec::new();
    let mut terms = Vec::new();
    for (pos, coeff) in data {
        terms.push(Component::new(coeff, &pos, stack, true, 0));
        positions.push(pos);
    }
    terms.push(word_bits(&wiring.words, stack));
    let mut claim = wiring.rhs;
    let mut rz = Vec::new();
    for j in 0..6 {
        let mut c0 = F192::ZERO;
        let mut quadratic = F192::ZERO;
        for term in &mut terms {
            let (a, b) = term.fold_and_dot(64 >> j, rz.last().copied());
            c0 += a;
            quadratic += b;
        }
        let (r, next) = round(ps, claim, c0, quadratic);
        rz.push(r);
        claim = next;
    }
    let last = rz[5];
    let words = terms.pop().unwrap();
    let basis = fold_pair(words.coef[0], words.coef[1], last);
    let mut sum_workspace = std::mem::take(&mut terms.last_mut().unwrap().bits);
    let parts = positions
        .into_iter()
        .zip(terms)
        .map(|(p, c)| (p, c.words(count, Some(last))))
        .collect();
    sum_workspace.resize(64 * count, F192::ZERO);
    Bound {
        rz,
        claim,
        parts,
        sum_workspace,
        basis,
        words: wiring.words,
    }
}

fn position_sums(stack: &[F64], p: usize, coeff: &[F192], lut: &Bits) -> Vec<F192> {
    parallel::fold_reduce(
        coeff.len().div_ceil(128),
        || vec![ACC_ZERO; p],
        |acc, tile| {
            let start = 128 * tile;
            for (i, &weight) in coeff[start..(start + 128).min(coeff.len())].iter().enumerate() {
                if weight == F192::ZERO {
                    continue;
                }
                for (v, word) in acc.iter_mut().zip(&stack[(start + i) * p..][..p]) {
                    *v ^= weight.mul_unreduced(lut.get(word.0));
                }
            }
        },
        |mut a, b| {
            for (a, b) in a.iter_mut().zip(b) {
                *a ^= b;
            }
            a
        },
    )
    .into_iter()
    .map(F192Unreduced::reduce)
    .collect()
}

fn accumulate(pair: &[[F192; 2]], acc: &mut [F192Unreduced; 2]) {
    for &[[a0, b0], [a1, b1]] in pair.as_chunks::<2>().0 {
        acc[0] ^= a0.mul_unreduced(b0);
        acc[1] ^= (a0 + a1).mul_unreduced(b0 + b1);
    }
}

pub(super) fn finish(ps: &mut Ps, stack: &[F64], mut bound: Bound) -> (Vec<F192>, Vec<F192>, F192) {
    let p = bound.parts[0].0.len();
    let pbits = p.ilog2() as usize;
    let count = bound.parts[0].1.len();
    let lut = Bits::new(&bound.rz);
    let mut sig_pairs = Vec::with_capacity(bound.parts.len() * p);
    for (pos, coeff) in &bound.parts {
        let vals = position_sums(stack, p, coeff, &lut);
        sig_pairs.extend(pos.iter().zip(vals).map(|(&a, b)| [a, b]));
    }

    let mut present = vec![false; count];
    for words in &bound.words {
        for &wd in words.keys() {
            present[wd] = true;
        }
    }
    let ids: Vec<_> = (0..count).filter(|&wd| present[wd]).collect();
    let mut table = parallel::map_collect(ids.len().div_ceil(WORD_TILE) + 1, |tile| {
        if tile == 0 {
            return sig_pairs.clone();
        }
        let start = (tile - 1) * WORD_TILE;
        let ids = &ids[start..(start + WORD_TILE).min(ids.len())];
        let mut table = Vec::with_capacity(ids.len() * p);
        for &wd in ids {
            for (i, words) in bound.words.iter().enumerate() {
                let weight = words.get(&wd).copied().unwrap_or(F192::ZERO);
                table.push([weight * bound.basis, lut.get(stack[wd * p + i].0)]);
            }
        }
        table
    });
    drop(bound.words);

    let mut claim = bound.claim;
    let mut ra = Vec::with_capacity(pbits + count.ilog2() as usize);
    for j in 0..pbits {
        let width = p >> j;
        let [c0, quadratic] = parallel::fold_reduce(
            table.len(),
            || [ACC_ZERO; 2],
            |acc, t| {
                for wd in table[t].chunks_exact(p) {
                    accumulate(&wd[..width], acc);
                }
            },
            |a, b| [a[0] ^ b[0], a[1] ^ b[1]],
        )
        .map(F192Unreduced::reduce);
        let (r, next) = round(ps, claim, c0, quadratic);
        ra.push(r);
        claim = next;
        parallel::chunks_mut(&mut table, 1, |_, tile| {
            for wd in tile[0].chunks_exact_mut(p) {
                for k in 0..width / 2 {
                    let [a0, b0] = wd[2 * k];
                    let [a1, b1] = wd[2 * k + 1];
                    wd[k] = [fold_pair(a0, a1, r), fold_pair(b0, b1, r)];
                }
            }
        });
    }
    let pos: Vec<_> = table[0].chunks_exact(p).map(|s| s[0][0]).collect();
    let mut sparse = vec![F192::ZERO; count];
    for (&wd, row) in ids.iter().zip(table[1..].iter().flat_map(|t| t.chunks_exact(p))) {
        sparse[wd] = row[0][0];
    }
    drop(table);

    let weights = eq_table_serial(&ra);
    // OPEN bit folds are finished. Reuse their pages for the word-indexed slices.
    let (sums, remainder) = bound.sum_workspace.as_chunks_mut::<64>();
    assert!(remainder.is_empty() && sums.len() == count);
    weighted_bits(&weights, stack, sums, |wd| wd);
    let ez = eq_table_serial(&bound.rz);
    let mut ab = parallel::map_collect(count, |wd| {
        [
            bound.parts.iter().zip(&pos).map(|((_, c), &w)| c[wd] * w).sum::<F192>() + sparse[wd],
            dot(&ez, &sums[wd]),
        ]
    });
    while ab.len() > 1 {
        let [c0, quadratic] = parallel::fold_reduce(
            ab.len().div_ceil(512),
            || [ACC_ZERO; 2],
            |acc, chunk| accumulate(&ab[chunk * 512..((chunk + 1) * 512).min(ab.len())], acc),
            |a, b| [a[0] ^ b[0], a[1] ^ b[1]],
        )
        .map(F192Unreduced::reduce);
        let (r, next) = round(ps, claim, c0, quadratic);
        ab = parallel::map_collect(ab.len() / 2, |i| {
            let [a0, b0] = ab[2 * i];
            let [a1, b1] = ab[2 * i + 1];
            [fold_pair(a0, a1, r), fold_pair(b0, b1, r)]
        });
        ra.push(r);
        claim = next;
    }
    assert_eq!(claim, ab[0][0] * ab[0][1], "linear wiring sumcheck terminal");

    let weights = eq_table_serial(&ra[pbits..]);
    let slices = parallel::fold_reduce(
        count.div_ceil(128),
        || [ACC_ZERO; 64],
        |acc, tile| {
            let start = tile * 128;
            let end = (start + 128).min(count);
            for (&weight, sums) in weights[start..end].iter().zip(&sums[start..end]) {
                for (dst, &sum) in acc.iter_mut().zip(sums) {
                    *dst ^= weight.mul_unreduced(sum);
                }
            }
        },
        |a, b| std::array::from_fn(|z| a[z] ^ b[z]),
    )
    .map(F192Unreduced::reduce);
    ps.add_scalars(&slices);
    (ra, slices.to_vec(), claim)
}
