use super::{BLOCK_WORDS, Bits, Element, Gate, MIXED, PACKS, SLOTS, carry, embed, extend_simd, kernels, mul_wide};

// Multiple product gates may query the same linear form on the same block.
pub(super) struct SharedForms<'a> {
    pub(super) taps: Vec<&'a [u16]>,
    pub(super) pairs: Vec<[usize; 2]>,
}

type CofactorGroup = (usize, Vec<(usize, Element)>);

impl<'a> SharedForms<'a> {
    pub(super) fn cofactors(&self, weights: &[Element]) -> Option<Vec<CofactorGroup>> {
        let mut uses = vec![0; self.taps.len()];
        for &[a, b] in &self.pairs {
            uses[a] += 1;
            uses[b] += 1;
        }
        let mut groups = vec![Vec::new(); uses.len()];
        for (&[a, b], &w) in self.pairs.iter().zip(weights) {
            let (factor, other) = if uses[a] >= uses[b] { (a, b) } else { (b, a) };
            groups[factor].push((other, w));
        }
        let groups: Vec<_> = groups.into_iter().enumerate().filter(|(_, g)| !g.is_empty()).collect();
        (4 * groups.len() <= self.pairs.len()).then_some(groups)
    }

    pub(super) fn add_cofactors(
        &self,
        input: &[Bits],
        cache: &mut [[u32; SLOTS]],
        groups: &[CofactorGroup],
        acc: &mut [[u128; 3]; SLOTS],
    ) {
        for (values, taps) in cache.iter_mut().zip(&self.taps) {
            let mut form = [0; BLOCK_WORDS];
            for &tap in *taps {
                for (v, x) in form.iter_mut().zip(input[tap as usize]) {
                    *v ^= x;
                }
            }
            values[..PACKS].copy_from_slice(&embed(&form));
        }
        for (factor, group) in groups {
            // Sum weighted partners on the Boolean packs. Extension to infinity is XOR-linear.
            let mut cofactor = [[0u128; 3]; PACKS];
            for &(other, w) in group {
                for (dst, &v) in cofactor.iter_mut().zip(&cache[other]) {
                    dst[0] ^= mul_wide(v.into(), w[0]);
                    dst[1] ^= mul_wide(v.into(), w[1]);
                    dst[2] ^= mul_wide(v.into(), w[2]);
                }
            }
            let cofactor = cofactor.map(|words| carry::<3, 4>(&words));
            let mut extended = [[0; SLOTS]; 7];
            for (j, ext) in extended.iter_mut().enumerate() {
                extend_simd(&cofactor.map(|w| (w[j / 2] >> (32 * (j % 2))) as u32), ext);
            }
            let mut x = [0; SLOTS];
            extend_simd(cache[*factor][..PACKS].try_into().unwrap(), &mut x);
            for i in 0..2 * MIXED {
                let word = |j: usize| u64::from(extended[j][i]) | (u64::from(extended[j + 1][i]) << 32);
                let v = u64::from(x[i]);
                acc[i][0] ^= mul_wide(v, word(0));
                // A 192-bit weight times two 24-bit embeddings occupies at most 238 bits.
                acc[i][1] ^= mul_wide(v, word(2));
                acc[i][2] ^= mul_wide(v, word(4)) ^ (mul_wide(v, extended[6][i].into()) << 64);
            }
        }
    }

    pub(super) fn new(gates: &'a [Gate]) -> Option<Self> {
        let plan = Self::index_pairs(gates);
        (plan.taps.len() <= gates.len()).then_some(plan)
    }

    // The skip caches every form. Later rounds use the number of common factors instead.
    pub(super) fn index_pairs(gates: &'a [Gate]) -> Self {
        let mut ids = std::collections::HashMap::new();
        let mut taps = Vec::new();
        let pairs = gates
            .iter()
            .map(|gate| {
                [1, 2].map(|k| {
                    let form = &*gate.taps[k];
                    *ids.entry(form).or_insert_with(|| {
                        taps.push(form);
                        taps.len() - 1
                    })
                })
            })
            .collect();
        Self { taps, pairs }
    }

    pub(super) fn extend(&self, input: &[Bits], cache: &mut [[u32; SLOTS]]) {
        for (dest, taps) in cache.iter_mut().zip(&self.taps) {
            let mut form = [0; BLOCK_WORDS];
            for &tap in *taps {
                for (v, x) in form.iter_mut().zip(input[tap as usize]) {
                    *v ^= x;
                }
            }
            self::kernels::embed_extend(&form, dest);
        }
    }
}
