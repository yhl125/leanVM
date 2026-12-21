use crate::sets::Batch;
use crate::stack::{
    CHALLENGE_SAMPLING, HINT_DECODING, MATRIX_SAMPLING, ROUNDING, SAMPLE_INDICES, SAMPLER_OUTPUT,
};
use primitives::field::F192;

pub const TABLES: [usize; 6] = [
    MATRIX_SAMPLING,
    CHALLENGE_SAMPLING,
    HINT_DECODING,
    SAMPLER_OUTPUT,
    SAMPLE_INDICES,
    ROUNDING,
];

// Supply beta only after the stack commitment. Local rows vary before positions.
pub fn trees(b: &Batch, beta: F192) -> [Vec<Vec<F192>>; 6] {
    let widths = TABLES.map(|i| 1 << b.layout.tables[i].rho);
    let mut levels = widths.map(|width| {
        vec![parallel::map_collect(b.positions.len() * width, |_| {
            F192::ONE
        })]
    });
    parallel::map_reduce_chunks_mut(
        levels.each_mut().map(|tree| tree[0].as_mut_slice()),
        widths,
        || (),
        || (),
        |_, _, pos, leaves| {
            b.positions[pos].keys(pos, |k, row, key| {
                leaves[k][row] = beta + F192::new(key, 0, 0);
            });
        },
        |_, _| (),
    );
    for tree in &mut levels {
        while tree.last().unwrap().len() > 1 {
            let child = tree.last().unwrap();
            let layer = if child.len() >= 2048 {
                parallel::map_collect(child.len() / 2, |i| child[2 * i] * child[2 * i + 1])
            } else {
                child.chunks_exact(2).map(|v| v[0] * v[1]).collect()
            };
            tree.push(layer);
        }
    }
    levels
}
