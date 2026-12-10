use super::{
    BLOCK, BLOCK_WORDS, Bits, Claim, F128, F128Unreduced, Gate, Layer, PACKS, ProverState, Transcript, convert_scalar,
    dot, eq_table, evaluate, grinding_bits, log_width, parallel, transpose64,
};

type Forms = [&'static [u16]; 3];
include!("../../generated/gates.rs");
mod selection;
use selection::{Direction, SELECT, Selection};

pub struct Family {
    p: usize,
    log_n: usize,
    words: &'static [usize],
    layers: Vec<Layer>,
    selection: Option<Selection>,
}

// One 512-instance block has 32 packs of 16 lanes. Absorb both low weights
// into the byte maps before visiting a column of that block.
struct BlockWeights(Vec<[F128; 256]>);

impl BlockWeights {
    fn new(mu: &[F128; 16], low: &[F128]) -> Self {
        let eq = eq_table(low);
        assert_eq!(eq.len(), PACKS);
        Self(
            (0..2 * PACKS)
                .map(|b| {
                    let mut t = [F128::ZERO; 256];
                    for i in 0..8 {
                        let w = eq[b / 2] * mu[8 * (b % 2) + i];
                        for j in 0..1 << i {
                            t[(1 << i) + j] = t[j] + w;
                        }
                    }
                    t
                })
                .collect(),
        )
    }

    #[inline]
    fn dot(&self, bits: &Bits) -> F128 {
        self.0
            .as_chunks::<8>()
            .0
            .iter()
            .zip(bits)
            .map(|(tables, w)| {
                tables
                    .iter()
                    .zip(w.to_le_bytes())
                    .map(|(t, b)| t[b as usize])
                    .sum::<F128>()
            })
            .sum::<F128>()
    }
}

impl Family {
    pub fn new(p: usize, family: usize) -> Self {
        let (words, shapes, taps, selection, extra) = match family {
            0..=2 => {
                let m = [3, 2, 0][family];
                (
                    BUTTERFLY_WORDS,
                    BUTTERFLY,
                    BUTTERFLY_TAPS,
                    Some(Selection::new(p, m)),
                    m,
                )
            }
            3 => (POINTWISE_WORDS, POINTWISE, POINTWISE_TAPS, None, 0),
            _ => unreachable!(),
        };
        let mut width = 1 + words.iter().sum::<usize>();
        let layers = taps
            .iter()
            .zip(shapes)
            .map(|(forms, &[products, linear, internal, input])| {
                assert_eq!(forms.len(), products + linear + internal + input);
                let gates = forms
                    .iter()
                    .map(|&f| {
                        assert!(f.into_iter().flatten().all(|&i| usize::from(i) < width));
                        Gate::new(f)
                    })
                    .collect();
                let layer = Layer {
                    prev_width: width,
                    products,
                    gates,
                };
                width = forms.len();
                layer
            })
            .collect();
        Self {
            p,
            log_n: p + 10 + extra,
            words,
            layers,
            selection,
        }
    }

    fn witness(&self, row: impl Fn(usize) -> [u32; 12] + Sync) -> Vec<Vec<Bits>> {
        let blocks = (1 << self.log_n) / BLOCK;
        let width = self.layers[0].prev_width;
        let mut inputs = vec![[0; BLOCK_WORDS]; blocks * width];
        let pack_word = |dest: &mut [Bits], word, lanes: &[[u32; 12]; 64]| {
            let mut pos = 1;
            for (m, &count) in self.words.iter().enumerate() {
                let mut columns = lanes.map(|a| u64::from(a[m]));
                transpose64(&mut columns);
                for &column in &columns[..count] {
                    dest[pos][word] = column;
                    pos += 1;
                }
            }
        };
        let signatures = 1 << self.p;
        if signatures >= BLOCK {
            const TILE: usize = 8;
            let blocks_per_slot = signatures / BLOCK;
            parallel::chunks_mut(&mut inputs, TILE * blocks_per_slot * width, |tile, dest| {
                for block in 0..blocks_per_slot {
                    for word in 0..BLOCK_WORDS {
                        let first = tile * TILE * signatures + block * BLOCK + 64 * word;
                        let mut rows = [[[0; 12]; 64]; TILE];
                        for lane in 0..64 {
                            for (slot, values) in rows.iter_mut().enumerate() {
                                values[lane] = row(first + lane + slot * signatures);
                            }
                        }
                        for (slot, values) in rows.iter().enumerate() {
                            let off = (slot * blocks_per_slot + block) * width;
                            let layer = &mut dest[off..off + width];
                            layer[0][word] = u64::MAX;
                            pack_word(layer, word, values);
                        }
                    }
                }
            });
        } else {
            parallel::chunks_mut(&mut inputs, width, |block, dest| {
                dest[0] = [u64::MAX; BLOCK_WORDS];
                for word in 0..BLOCK_WORDS {
                    let lanes = std::array::from_fn(|i| row(block * BLOCK + 64 * word + i));
                    pack_word(dest, word, &lanes);
                }
            });
        }
        let mut witness = vec![inputs];
        witness.extend(
            self.layers
                .iter()
                .map(|layer| vec![[0; BLOCK_WORDS]; blocks * layer.gates.len()]),
        );
        let (input, next) = witness.split_first_mut().unwrap();
        let outputs: Vec<_> = next.iter_mut().map(|v| parallel::SendPtr(v.as_mut_ptr())).collect();
        parallel::for_each(blocks, |block| {
            let mut prev = &input[block * width..][..width];
            for (depth, (layer, dest)) in self.layers.iter().zip(&outputs).enumerate() {
                let size = layer.gates.len();
                // SAFETY: each task owns its block in each distinct allocation until the dispatch ends.
                let out = unsafe { dest.slice(block * size, size) };
                if let Some(s) = self.selection.as_ref().filter(|_| depth == SELECT) {
                    s.fill_block(block, prev, out);
                } else {
                    for (dst, gate) in out.iter_mut().zip(&layer.gates).take(layer.products) {
                        let [z, x, y] = [0, 1, 2].map(|k| gate.form(prev, k));
                        *dst = std::array::from_fn(|i| z[i] ^ (x[i] & y[i]));
                    }
                    for (dst, gate) in out.iter_mut().zip(&layer.gates).skip(layer.products) {
                        *dst = match &*gate.taps[0] {
                            &[i] => prev[i as usize],
                            _ => gate.form(prev, 0),
                        };
                    }
                }
                prev = out;
            }
        });
        witness
    }

    fn start_bits(&self) -> usize {
        self.log_n + log_width(self.layers.last().unwrap().gates.len())
    }

    fn initial(&self, r: &[F128]) -> Claim {
        let width = self.layers.last().unwrap().gates.len();
        let weights = eq_table(&r[self.log_n..])[..width].to_vec();
        Claim {
            value: weights.iter().copied().sum(),
            mu: eq_table(&r[..4]).try_into().unwrap(),
            point: r[4..self.log_n].to_vec(),
            weights,
        }
    }

    fn stage_targets(&self, input: &[Bits], c: &Claim) -> [F128; 8] {
        let at = self.p - 4 + 7;
        let without_stage = [&c.point[..at], &c.point[at + 3..]].concat();
        let (low, high) = without_stage.split_at(PACKS.ilog2() as usize);
        let weights = BlockWeights::new(&c.mu, low);
        let eq = eq_table(high);
        let width = c.weights.len();
        parallel::fold_reduce(
            input.len() / width,
            || [F128Unreduced::ZERO; 8],
            |sum, block| {
                let first = block * PACKS;
                let stage = (first >> at) & 7;
                let offset = (first & ((1 << at) - 1)) | ((first >> (at + 3)) << at);
                let mut columns = F128Unreduced::ZERO;
                for (bits, &weight) in input[block * width..][..width].iter().zip(&c.weights) {
                    columns ^= weight.mul_unreduced(weights.dot(bits));
                }
                sum[stage] ^= eq[offset / PACKS].mul_unreduced(columns.reduce());
            },
            |a, b| std::array::from_fn(|i| a[i] ^ b[i]),
        )
        .map(F128Unreduced::reduce)
    }

    pub fn prove(&self, ps: &mut ProverState, row: impl Fn(usize) -> [u32; 12] + Sync) -> (Claim, Vec<F128>) {
        let mut witness = self.witness(row);
        let bits = self.start_bits();
        ps.grind(grinding_bits(bits as u128));
        let mut c = self.initial(&ps.sample_vec(bits));
        let terminal = witness.pop().unwrap();
        if !terminal.iter().flatten().all(|&v| v == u64::MAX) {
            c.value = evaluate(&terminal, &c);
        }
        drop(terminal);
        ps.add_scalar(c.value);
        for (depth, layer) in self.layers.iter().enumerate().rev() {
            c = match &self.selection {
                Some(s) if depth == SELECT => s.prove(ps, &witness[depth], &c, layer.prev_width),
                _ => layer.prove(ps, &witness[depth], &c),
            };
            if depth > 0 {
                witness.pop();
            }
        }
        let targets = if self.selection.is_some() {
            let d = self.stage_targets(&witness[0], &c);
            let at = self.p - 4 + 7;
            assert_eq!(dot(&eq_table(&c.point[at..at + 3]), &d), c.value, "BF stage split");
            ps.add_scalars(&d);
            d.to_vec()
        } else {
            vec![c.value]
        };
        (c, targets)
    }

    pub fn verify(&self, tr: &mut Transcript<'_>) -> Result<(Claim, Vec<F128>), String> {
        let err = |e: verifier::VerifierError| e.to_string();
        let bits = self.start_bits();

        tr.grind_check(grinding_bits(bits as u128)).map_err(err)?;
        let mut c = self.initial(&tr.samples(bits).into_iter().map(convert_scalar).collect::<Vec<_>>());
        if convert_scalar::<_, F128>(tr.next_scalar().map_err(err)?) != c.value {
            return Err("prescribed terminal evaluation".into());
        }
        for (depth, layer) in self.layers.iter().enumerate().rev() {
            c = match &self.selection {
                Some(s) if depth == SELECT => s.verify(tr, &c, layer.prev_width),
                _ => layer.verify(tr, &c),
            }
            .map_err(|e| format!("layer {} {e}", depth + 1))?;
        }
        let targets = if self.selection.is_some() {
            let d: Vec<_> = tr
                .next_scalars(8)
                .map_err(err)?
                .into_iter()
                .map(convert_scalar)
                .collect();
            let at = self.p - 4 + 7;
            if dot(&eq_table(&c.point[at..at + 3]), &d) != c.value {
                return Err("BF stage split".into());
            }
            d
        } else {
            vec![c.value]
        };
        Ok((c, targets))
    }
}
