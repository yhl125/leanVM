use keccak256::keccak_f;

pub type State = [u64; 25];

pub struct Permutations {
    pub inputs: [State; 128],
    pub outputs: [State; 128],
}

impl Default for Permutations {
    fn default() -> Self {
        Self {
            inputs: [[0; 25]; 128],
            outputs: [[0; 25]; 128],
        }
    }
}

pub fn permutation_slot(index: usize) -> usize {
    8 * (index / 2) + 6 + index % 2
}

impl Permutations {
    pub fn sponge(&mut self, indices: &[usize], rate: usize, suffix: u8, data: &[u8]) -> Vec<u8> {
        let nblocks = 1 + data.len() / rate;
        assert!(indices.len() >= nblocks);
        let mut padded = vec![0; rate * nblocks];
        padded[..data.len()].copy_from_slice(data);
        padded[data.len()] = suffix;
        *padded.last_mut().unwrap() |= 0x80;
        let mut state = [0; 25];
        let mut output = Vec::new();
        for (b, &t) in indices.iter().enumerate() {
            if b < nblocks {
                for (l, x) in padded[b * rate..(b + 1) * rate].chunks_exact(8).enumerate() {
                    state[l] ^= u64::from_le_bytes(x.try_into().unwrap());
                }
            }
            self.inputs[t] = state;
            keccak_f(&mut state);
            self.outputs[t] = state;
            if b + 1 >= nblocks {
                for lane in &state[..rate / 8] {
                    output.extend(lane.to_le_bytes());
                }
            }
        }
        output
    }
}
