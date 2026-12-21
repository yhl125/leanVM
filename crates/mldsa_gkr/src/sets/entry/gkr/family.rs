use super::{
    BLOCK, Bits, Claim, F192, F192Unreduced, Gate, Layer, PACKS, ProverState, Transcript, dot,
    eq_table, evaluate, log_width,
};

type Forms = [&'static [u16]; 3];
use crate::kernels::family::{Family as Packed, LOGS};
use crate::sets::{Batch, Set};
macro_rules! graph {
    ($name:ident, $source:literal) => {
        #[allow(dead_code)]
        mod $name {
            use super::*;
            include!($source);
            pub(super) fn spec(
                id: usize,
            ) -> (
                &'static [usize],
                &'static [[usize; 4]],
                &'static [&'static [Forms]],
                Option<(&'static Direction, &'static [[u16; 2]])>,
            ) {
                if id == 3 {
                    (POINTWISE_WORDS, POINTWISE, POINTWISE_TAPS, None)
                } else {
                    (
                        BUTTERFLY_WORDS,
                        BUTTERFLY,
                        BUTTERFLY_TAPS,
                        Some((&FORWARD, FIXED)),
                    )
                }
            }
        }
    };
}
graph!(small, "../../../../generated/65/gates.rs");
graph!(large, "../../../../generated/87/gates.rs");
mod selection;
use selection::{Direction, SELECT, Selection};

pub struct Family {
    p: usize,
    log_n: usize,
    packed: Packed,
    layers: Vec<Layer>,
    selection: Option<Selection>,
}

// One 512-instance block has 32 packs of 16 lanes. Absorb both low weights
// into the byte maps before visiting a column of that block.
struct BlockWeights(Vec<[F192; 256]>);

impl BlockWeights {
    fn new(mu: &[F192; 16], low: &[F192]) -> Self {
        let eq = eq_table(low);
        assert_eq!(eq.len(), PACKS);
        Self(
            (0..2 * PACKS)
                .map(|b| {
                    let mut t = [F192::ZERO; 256];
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
    fn dot(&self, bits: &Bits) -> F192 {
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
                    .sum::<F192>()
            })
            .sum::<F192>()
    }
}

impl Family {
    pub fn new(set: Set, p: usize, family: usize) -> Self {
        let (words, shapes, taps, dir) = match set {
            Set::Dsa65 => small::spec(family),
            Set::Dsa87 => large::spec(family),
        };
        let selection = dir.map(|(direction, fixed)| Selection {
            direction,
            fixed,
            signature_bits: p,
            member_bits: LOGS[family] - 10,
        });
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
            log_n: p + LOGS[family],
            packed: Packed::new(set, family),
            layers,
            selection,
        }
    }
    fn witness(&self, b: &Batch) -> Vec<Vec<Bits>> {
        let blocks = (1 << self.log_n) / BLOCK;
        let mut levels: Vec<_> = std::iter::once(self.layers[0].prev_width)
            .chain(self.layers.iter().map(|l| l.gates.len()))
            .map(|width| vec![[0; BLOCK / 64]; width * blocks])
            .collect();
        let mut outputs: Vec<_> = (0..blocks)
            .map(|_| Vec::with_capacity(levels.len()))
            .collect();
        for level in &mut levels {
            let width = level.len() / blocks;
            for (out, chunk) in outputs.iter_mut().zip(level.chunks_exact_mut(width)) {
                out.push(chunk);
            }
        }
        parallel::for_each_mut(&mut outputs, |block, out| {
            let first = block * BLOCK;
            self.packed.layers(
                b.positions.len(),
                first,
                self.packed.witness_inputs(b, first),
                |i, cols| out[i].copy_from_slice(cols),
            );
        });
        levels
    }
    fn start_bits(&self) -> usize {
        self.log_n + log_width(self.layers.last().unwrap().gates.len())
    }

    fn initial(&self, r: &[F192]) -> Claim {
        let width = self.layers.last().unwrap().gates.len();
        let weights = eq_table(&r[self.log_n..])[..width].to_vec();
        Claim {
            value: weights.iter().copied().sum(),
            mu: eq_table(&r[..4]).try_into().unwrap(),
            point: r[4..self.log_n].to_vec(),
            weights,
        }
    }

    fn stage_targets(&self, input: &[Bits], c: &Claim) -> [F192; 8] {
        let at = self.p - 4 + 7;
        let without_stage = [&c.point[..at], &c.point[at + 3..]].concat();
        let (low, high) = without_stage.split_at(PACKS.ilog2() as usize);
        let weights = BlockWeights::new(&c.mu, low);
        let eq = eq_table(high);
        let width = c.weights.len();
        parallel::fold_reduce(
            input.len() / width,
            || [F192Unreduced::ZERO; 8],
            |sum, block| {
                let first = block * PACKS;
                let stage = (first >> at) & 7;
                let offset = (first & ((1 << at) - 1)) | ((first >> (at + 3)) << at);
                let mut columns = F192Unreduced::ZERO;
                for (bits, &weight) in input[block * width..][..width].iter().zip(&c.weights) {
                    columns ^= weight.mul_unreduced(weights.dot(bits));
                }
                sum[stage] ^= eq[offset / PACKS].mul_unreduced(columns.reduce());
            },
            |a, b| std::array::from_fn(|i| a[i] ^ b[i]),
        )
        .map(F192Unreduced::reduce)
    }

    pub fn prove(&self, ps: &mut ProverState, batch: &Batch) -> (Claim, Vec<F192>) {
        let mut witness = self.witness(batch);
        let bits = self.start_bits();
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
            assert_eq!(
                dot(&eq_table(&c.point[at..at + 3]), &d),
                c.value,
                "BF stage split"
            );
            ps.add_scalars(&d);
            d.to_vec()
        } else {
            vec![c.value]
        };
        (c, targets)
    }

    pub fn verify(&self, tr: &mut Transcript<'_>) -> Result<(Claim, Vec<F192>), String> {
        let err = |e: verifier::VerifierError| e.to_string();
        let bits = self.start_bits();

        let mut c = self.initial(
            &tr.samples(bits)
                .into_iter()
                .map(F192::from)
                .collect::<Vec<_>>(),
        );
        if F192::from(tr.next_scalar().map_err(err)?) != c.value {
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
                .map(F192::from)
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
