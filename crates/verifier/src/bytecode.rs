//! The program a proof is about, prepared once so that verifying many proofs of it hashes its bytecode once.

use crate::field::{E, K, times_x};
use crate::hash::{Digest, keccak_hash};
use crate::layout::*;
use crate::multilinear::eq_kernel;
use crate::{VerifierError, require};
use std::collections::BTreeMap;

/// The stacked bytecode multilinear, prepared to be evaluated, and the Fiat-Shamir IV it gives every transcript.
///
/// The multilinear is fixed while the points vary, so its values on the hypercube are grouped once (`blocks`).
#[derive(Clone, Debug)]
pub struct Bytecode {
    len: usize,
    pub(crate) fiat_shamir_iv: Digest,
    /// The values cut into blocks of `2^BLOCK_LOG` consecutive ones: a block's index is the high coordinates, a
    /// position within it the low ones. Group equal values after subtracting the block's offset, omitting zeros.
    blocks: Vec<Block>,
}

/// Positions of each word occupy consecutive entries, in the order of the word counts.
#[derive(Clone, Debug)]
struct Block {
    offset: K,
    // Each run has one base and a count of words. Store their multiplicities in descending power order.
    runs: Vec<(K, usize)>,
    counts: Vec<usize>,
    positions: Vec<u16>,
}

/// How many low coordinates one block of [`Bytecode::evaluate`] spans: their eq table stays in cache.
const BLOCK_LOG: usize = 16;
const _: () = assert!(BLOCK_LOG <= u16::BITS as usize, "a position within a block is a u16");

impl Bytecode {
    /// The Fiat-Shamir IV every transcript of this program starts from.
    pub fn fiat_shamir_iv(&self) -> [u8; 32] {
        self.fiat_shamir_iv.0
    }

    /// From the multilinear's values on the hypercube, LSB-first: what `isa::Program::stacked_bytecode` returns.
    /// Rejects a bytecode that is not the encoding of a program (`is_valid_encoding_of_a_leanisa_program`).
    pub fn new(stacked_bytecode: &[u64]) -> Result<Self, VerifierError> {
        require(
            is_valid_encoding_of_a_leanisa_program(stacked_bytecode),
            VerifierError::BytecodeShape,
        )?;
        let fiat_shamir_iv = {
            let iv_preimage: Vec<u8> = TAG
                .iter()
                .copied()
                .chain(stacked_bytecode.iter().flat_map(|word| word.to_le_bytes()))
                .collect();
            keccak_hash(&iv_preimage)
        };
        let blocks = stacked_bytecode
            .chunks(1 << BLOCK_LOG)
            .map(|block| {
                let mut members = BTreeMap::<u64, Vec<u16>>::new();
                for (position, &word) in block.iter().enumerate().filter(|&(_, &word)| word != 0) {
                    members.entry(word).or_default().push(position as u16);
                }
                // A full block's low weights sum to one: each coordinate contributes (1 - r) + r.
                // With no zeros, subtracting the mode (XOR in K) drops its positions and creates no new ones.
                let offset = if (2..=16).contains(&members.len())
                    && members.values().map(Vec::len).sum::<usize>() == 1 << BLOCK_LOG
                {
                    let (&mode, _) = members.iter().max_by_key(|(_, at)| at.len()).unwrap();
                    members.remove(&mode);
                    members = members.into_iter().map(|(word, at)| (word ^ mode, at)).collect();
                    K(mode)
                } else {
                    K(0)
                };

                // Keep an empty count for each missing power so Horner still steps through every exponent.
                let mut gaps = Vec::new();
                for &word in members.keys() {
                    let start = gaps.len();
                    let mut next = times_x(word);
                    while !members.contains_key(&next) {
                        if gaps.len() - start == 4 {
                            gaps.truncate(start);
                            break;
                        }
                        gaps.push(next);
                        next = times_x(next);
                    }
                }
                for word in gaps {
                    members.entry(word).or_default();
                }
                // Nonzero words form one x-cycle longer than any block. Start each run at a missing predecessor.
                let mut heads: Vec<_> = members
                    .keys()
                    .copied()
                    .filter(|&word| {
                        let prev = (word >> 1) ^ ((word & 1) * 0x8000_0000_0000_000d);
                        !members.contains_key(&prev)
                    })
                    .collect();
                heads.sort_by_key(|word| members[word].len());
                let mut positions = Vec::with_capacity(members.values().map(Vec::len).sum());
                let mut counts = Vec::with_capacity(members.len());
                let mut runs = Vec::with_capacity(heads.len());
                for base in heads {
                    let (start, first) = (positions.len(), counts.len());
                    let mut word = base;
                    while let Some(at) = members.remove(&word) {
                        counts.push(at.len());
                        positions.extend(at);
                        word = times_x(word);
                    }
                    positions[start..].reverse();
                    counts[first..].reverse();
                    runs.push((K(base), counts.len() - first));
                }
                assert!(members.is_empty());
                Block {
                    offset,
                    runs,
                    counts,
                    positions,
                }
            })
            .collect();
        Ok(Self {
            len: stacked_bytecode.len(),
            fiat_shamir_iv,
            blocks,
        })
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The multilinear at an LSB-first `point`, equal to `multilinear_eval` of its values.
    ///
    /// The low coordinates' eq table weighs the values of a block, and the high coordinates' weighs the blocks. Within
    /// a block, use Horner's rule for consecutive powers of x and scale once per run.
    pub fn evaluate(&self, point: &[E]) -> Result<E, VerifierError> {
        require(
            point.len() < 64 && self.len == 1 << point.len(),
            VerifierError::MultilinearSize,
        )?;
        let (low, high) = point.split_at(point.len().min(BLOCK_LOG));
        let (low_weights, high_weights) = (eq_kernel(low), eq_kernel(high));
        let block_value = |block: &Block| {
            // A constant block (common in program padding) has the same value at every point.
            if block.positions.len() == low_weights.len() && block.counts.len() == 1 {
                return E::from(block.runs[0].0);
            }
            let mut positions = block.positions.as_slice();
            let mut counts = block.counts.as_slice();
            let mut total = E::from(block.offset);
            for &(base, len) in &block.runs {
                let (run, rest) = counts.split_at(len);
                counts = rest;
                let mut acc = E::ZERO;
                for &count in run {
                    let (at, rest) = positions.split_at(count);
                    positions = rest;
                    let sum = at.iter().map(|&i| low_weights[i as usize]).sum::<E>();
                    acc = acc.times_x() + sum;
                }
                total += acc * base;
            }
            total
        };
        Ok(self
            .blocks
            .iter()
            .zip(&high_weights)
            .map(|(block, &weight)| weight * block_value(block))
            .sum())
    }
}

fn is_valid_encoding_of_a_leanisa_program(stacked_bytecode: &[u64]) -> bool {
    let n = stacked_bytecode.len() >> BUS_BITS;
    let instruction = |pc: usize| {
        let slot = |s: usize| stacked_bytecode[s * n + pc];
        let zero_from = |first: usize| (first..1 << BUS_BITS).all(|s| slot(s) == 0);
        (0..3).all(|s| slot(s) == 0)
            && match (0..N_TABLES).find(|&op| slot(3) == 1 << op) {
                Some(OP_DEREF) => matches!((slot(7), slot(8)), (0, 0) | (1, 0) | (0, 1)) && zero_from(9),
                Some(OP_KECCAK) => {
                    keccak_flags_are_valid(slot(KECCAK_BYTECODE_FLAG_SLOT)) && zero_from(KECCAK_BYTECODE_FLAG_SLOT + 1)
                }
                Some(OP_SET) => zero_from(8),
                Some(_) => zero_from(7),
                None => false,
            }
    };
    n.is_power_of_two()
        && stacked_bytecode.len() == n << BUS_BITS
        && n <= 1 << MAX_LOG_BYTECODE
        && (0..n).all(instruction)
}

/// The bytecode slot of a `KECCAK`'s flag word: after the opcode and the ten offsets.
pub const KECCAK_BYTECODE_FLAG_SLOT: usize = 14;

/// A `KECCAK`'s flag operand, bit `k` its flag `k` (`g = x`): no bit from `KECCAK_FLAGS` on; exactly one write mode,
/// the state, its first two cells or a placed write; the odd output layout only for the state; the value slots read
/// on an even row.
pub fn keccak_flags_are_valid(word: u64) -> bool {
    let flag = |k: usize| word >> k & 1 == 1;
    let modes = (word >> KECCAK_FLAG_PLACE).count_ones()
        + u32::from(flag(KECCAK_FLAG_STATE))
        + u32::from(flag(KECCAK_FLAG_TWO));
    word >> KECCAK_FLAGS == 0
        && modes == 1
        && !(flag(KECCAK_FLAG_OUT_ODD) && !flag(KECCAK_FLAG_STATE))
        && !(flag(KECCAK_FLAG_VAL) && flag(KECCAK_FLAG_IN_ODD))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field::xorshift;
    use crate::layout::OP_XOR;
    use crate::multilinear::multilinear_eval;

    #[test]
    fn modal_blocks_match_the_fold() {
        let n = 1 << BLOCK_LOG;
        let mut code = vec![0; n << BUS_BITS];
        code[3 * n..4 * n].fill(1 << OP_XOR);
        for (block, distinct) in code[4 * n..7 * n].chunks_mut(n).zip([2, 16, 17]) {
            block.fill(1);
            for (i, x) in block.iter_mut().rev().take(distinct - 1).enumerate() {
                *x = i as u64 + 2;
            }
        }
        let table = Bytecode::new(&code).unwrap();
        assert!(table.blocks[0].runs.is_empty());
        assert_eq!(table.blocks[3].offset, K(0));
        assert_eq!(table.blocks[3].counts, [n]);
        for (block, (offset, stored)) in table.blocks[4..7].iter().zip([(1, 1), (1, 15), (0, n)]) {
            assert_eq!((block.offset, block.positions.len()), (K(offset), stored));
        }
        check_fold(&table, &code);
    }

    #[test]
    fn power_gaps_match_the_fold() {
        let n = 1 << BLOCK_LOG;
        let mut code = vec![0; n << BUS_BITS];
        code[3 * n..4 * n].fill(1 << OP_XOR);
        // Pairs are at least five empty steps apart. Only the last pair must stay split.
        for gap in 0..=5 {
            let base = 1 << (11 * gap);
            code[4 * n + 2 * gap] = base;
            code[4 * n + 2 * gap + 1] = base << (gap + 1);
        }
        code[5 * n..6 * n].fill(7);
        code[5 * n..5 * n + 2].copy_from_slice(&[0, 9]);
        let table = Bytecode::new(&code).unwrap();
        let block = &table.blocks[4];
        assert_eq!(
            block.runs.iter().map(|&(_, len)| len).collect::<Vec<_>>(),
            [2, 3, 4, 5, 6, 1, 1]
        );
        assert_eq!(block.positions.len(), 12);
        assert_eq!(table.blocks[5].offset, K(0));
        check_fold(&table, &code);
    }

    fn check_fold(table: &Bytecode, code: &[u64]) {
        let words: Vec<_> = code.iter().copied().map(K).collect();
        let mut next = crate::field::random_e(47);
        let point = [(); BLOCK_LOG + BUS_BITS].map(|_| next());
        for r in [[E::ZERO; BLOCK_LOG + BUS_BITS], point] {
            assert_eq!(table.evaluate(&r), multilinear_eval(&words, &r));
        }
    }

    #[test]
    fn bytecode_and_point_shapes() {
        let mut code = [0; 1 << BUS_BITS];
        assert_eq!(Bytecode::new(&code).unwrap_err(), VerifierError::BytecodeShape);
        code[3] = 1 << OP_XOR;
        let table = Bytecode::new(&code).unwrap();
        assert_eq!(table.blocks[0].offset, K(0));
        for len in [BUS_BITS - 1, BUS_BITS + 1, 64] {
            assert_eq!(table.evaluate(&vec![E::ZERO; len]), Err(VerifierError::MultilinearSize));
        }
    }

    #[test]
    fn guest_images_match_the_fold() {
        // The aggregation crate depends on this crate. Supply its stacked words as little-endian u64 files.
        let Some(dir) = std::env::var_os("MLDSA_STACKED_WORDS") else {
            eprintln!("Set MLDSA_STACKED_WORDS to test the common image");
            return;
        };
        let image = "common";
        let bytes = std::fs::read(std::path::Path::new(&dir).join(image)).unwrap();
        let (chunks, tail) = bytes.as_chunks::<8>();
        assert!(tail.is_empty());
        let code: Vec<_> = chunks.iter().copied().map(u64::from_le_bytes).collect();
        let table = Bytecode::new(&code).unwrap();
        let words: Vec<_> = code.into_iter().map(K).collect();
        for seed in 0..=64u64 {
            let mut next = crate::field::random_e(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
            let point: Vec<_> = (0..table.len().ilog2()).map(|_| next()).collect();
            let got = table.evaluate(&point).unwrap();
            let expected = multilinear_eval(&words, &point).unwrap();
            assert_eq!(got, expected, "{image} seed {seed} at {point:?}");
            println!("fold {image} {seed} {got:?} {expected:?}");
        }
    }

    #[test]
    fn power_runs_match_the_fold() {
        let n = 1 << BLOCK_LOG;
        let mut code = vec![0; n << BUS_BITS];
        code[3 * n..4 * n].fill(1 << OP_XOR);
        let mut x = 1u64 << 63;
        for row in code[4 * n..5 * n].chunks_mut(3) {
            row.fill(x);
            x = times_x(x);
        }
        code[5 * n..6 * n].fill(27);
        code[6 * n..6 * n + 5].copy_from_slice(&[4, 1, 4, 32, 2]);
        let table = Bytecode::new(&code).unwrap();
        let words: Vec<_> = code.into_iter().map(K).collect();
        for point in [
            [E::ZERO; BLOCK_LOG + BUS_BITS],
            [E::new(5, 7, 11); BLOCK_LOG + BUS_BITS],
        ] {
            assert_eq!(table.evaluate(&point), multilinear_eval(&words, &point));
        }
    }

    #[test]
    fn evaluate_matches_the_fold() {
        // Programs of XORs with random operands: distinct words, a repeated one (the opcode), zero slots, at the
        // largest size zero blocks (slots 7 to 15), and points on both sides of the block split.
        let mut next = xorshift(0x9E37_79B9_7F4A_7C15);
        for variables in [BUS_BITS, BUS_BITS + 3, BLOCK_LOG, BLOCK_LOG + 2] {
            let n = 1 << (variables - BUS_BITS);
            let mut stacked_bytecode = vec![0u64; 1 << variables];
            stacked_bytecode[3 * n..4 * n].fill(1 << OP_XOR);
            stacked_bytecode[4 * n..7 * n].fill_with(&mut next);
            let point: Vec<E> = (0..variables).map(|_| E::new(next(), next(), next())).collect();
            let words: Vec<K> = stacked_bytecode.iter().map(|&word| K(word)).collect();
            let bytecode = Bytecode::new(&stacked_bytecode).expect("a program");
            assert_eq!(bytecode.evaluate(&point), multilinear_eval(&words, &point));
        }
    }
}
