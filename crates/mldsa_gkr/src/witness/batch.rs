use crate::{Error, PADDING_RECORD, Record, padding, schedule::Preflight, statement};
use crate::{NODE_LABEL, PADDING_LEAF_LABEL, REAL_LEAF_LABEL, STATEMENT_LABEL};
use crate::{SIGNATURE_OFFSET, SIGNED_RECORD_BYTES, parallel};
use crate::{pack, stack};
use crate::{rows, sponge::permutation_slot, witness};
use experimental_keccak_gkr::Witness;
use stable_primitives::field::F64;

use verifier::Digest;

pub struct Batch {
    pub p: usize,
    pub n: usize,
    pub digest: Digest,
    pub positions: Vec<witness::Position>,
    pub stack: Vec<F64>,
    pub tables: Vec<rows::Table>,
    pub layout: stack::Layout,
    pub keccak: Witness,
}

pub fn build(input: &[[u8; SIGNED_RECORD_BYTES]], shape: Preflight) -> Result<Batch, Error> {
    let records: Vec<_> = input.iter().map(Record::from).collect();
    let n = shape.count;
    let digest = statement(&records)?;
    let p = shape.padded;
    let tables = stack::constraint_tables();
    let layout = stack::Layout::new(&tables);
    let get = |i: usize| input.get(i).unwrap_or(PADDING_RECORD);
    let positions = parallel::map_collect(p, |i| {
        let r = records.get(i).copied().unwrap_or(padding());
        let mut w = witness::position(r.pk, r.message, &get(i)[SIGNATURE_OFFSET..])?;
        let is_real = i < n;
        let tag = if is_real { REAL_LEAF_LABEL } else { PADDING_LEAF_LABEL };
        let data = [tag.as_slice(), &(i as u32).to_le_bytes(), r.pk, r.message, r.prefix].concat();
        let bytes = w
            .permutations
            .sponge(&(20..31).map(permutation_slot).collect::<Vec<_>>(), 136, 1, &data);
        let leaf: [u8; 32] = bytes[..32].try_into().unwrap();
        Ok::<_, &'static str>((w, leaf))
    });
    let (mut positions, leaves): (Vec<_>, Vec<_>) =
        positions.into_iter().collect::<Result<_, _>>().map_err(Error::Record)?;
    let mut heap = vec![[0u8; 32]; p];
    heap.extend(leaves);
    for i in (0..p).rev() {
        let data = if i == 0 {
            [
                STATEMENT_LABEL.as_slice(),
                &(n as u32).to_le_bytes(),
                &p.ilog2().to_le_bytes(),
                &1u32.to_le_bytes(),
                &[0; 4],
                &heap[1],
            ]
            .concat()
        } else {
            [NODE_LABEL.as_slice(), &heap[2 * i], &heap[2 * i + 1]].concat()
        };
        let bytes = positions[i].permutations.sponge(&[permutation_slot(31)], 136, 1, &data);
        heap[i].copy_from_slice(&bytes[..32]);
    }
    assert_eq!(heap[0], digest.0);
    let words = parallel::map_collect(p, |i| {
        let signed = get(i);
        let r = Record::from(signed);
        pack::pack(
            &layout,
            &tables,
            &positions[i],
            r.pk,
            r.message,
            &signed[SIGNATURE_OFFSET..],
        )
    })
    .into_iter()
    .collect::<Result<Vec<_>, _>>()
    .map_err(Error::Record)?;
    let shape = experimental_keccak_gkr::Shape::new(128 * p, 12);
    let generated = shape.slots() * 128;
    let mut stack = Vec::new();
    let words_required = (stack::WORDS * p).next_power_of_two();
    stack
        .try_reserve_exact(words_required)
        .map_err(|_| Error::Resource("stack allocation"))?;
    stack.resize(words_required, F64::ZERO);
    // The Keccak generator fills the leading lanes. Transpose only the occupied remainder.
    parallel::chunks_mut(&mut stack[generated * p..stack::WORDS * p], 32 * p, |tile, dst| {
        let first = generated + tile * 32;
        for (pos, table) in words.iter().enumerate() {
            for (row, &w) in dst.chunks_exact_mut(p).zip(&table.words[first..]) {
                row[pos] = F64(w);
            }
        }
    });
    drop(words);
    let inputs = parallel::map_collect(128 * p, |i| positions[i % p].permutations.inputs[i / p]);
    // The remaining slots carry lattice and sampler constraints.
    let states = &mut stack[..shape.slots() * shape.n()];
    let words = stable_primitives::cast_slice_mut::<_, u64>(states);
    let states = experimental_primitives::cast_slice_mut(words);
    // SAFETY: generate writes initialized field words into this initialized slice.
    let keccak = Witness::generate(shape, &inputs, unsafe {
        experimental_primitives::as_uninit_mut(states)
    });
    Ok(Batch {
        p,
        n,
        digest,
        positions,
        stack,
        tables,
        layout,
        keccak,
    })
}
