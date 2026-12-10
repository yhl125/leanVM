use crate::boundary::Boundary;
use crate::common::{convert_scalar, field_from_usize};
use crate::gkr::Family;
use crate::product;
use crate::witness::batch::build;
use crate::{Error, Record, pcs, schedule, statement};
use crate::{linear, parallel, row, stack};
use stable_primitives::field::F128;
use verifier::{Digest, Transcript, VerifierError};

const CIRCUIT_NAMES: [&str; 4] = [
    "eight-polynomial forward NTT",
    "four-polynomial forward NTT",
    "single-polynomial forward NTT",
    "pointwise multiplication",
];

pub const IV: Digest = Digest([
    0x11, 0x64, 0xf1, 0x67, 0xd5, 0x42, 0xaf, 0x4c, 0x6e, 0x7d, 0xb3, 0xb0, 0x36, 0xbb, 0x1a, 0x28, 0x3b, 0x55, 0x27,
    0x49, 0x6e, 0x8a, 0x15, 0x22, 0xeb, 0x2a, 0xd, 0xe1, 0x9c, 0xf3, 0xa0, 0xe9,
]);

/// Check an inner proof for ordered 32-byte messages with empty context.
/// Supply the memory budget available to this verification.
pub fn verify(records: &[Record], proof: &[u8], available_bytes: usize) -> Result<(), Error> {
    let shape = schedule::preflight(records.len())?;
    shape.check_verifier_memory(available_bytes)?;
    read(records, proof).map(drop)
}

/// Verify the proof and return the scalars and openings consumed by the leaf guest.
pub fn read(records: &[Record], proof: &[u8]) -> Result<verifier::Read, Error> {
    read_inner(records, proof, true)
}

/// Read the scalars and openings for a leaf guest that checks the linear wiring itself.
pub fn read_for_leaf(records: &[Record], proof: &[u8]) -> Result<verifier::Read, Error> {
    read_inner(records, proof, false)
}

fn read_inner(records: &[Record], proof: &[u8], check_wiring: bool) -> Result<verifier::Read, Error> {
    let shape = schedule::preflight(records.len())?;
    read_proof(shape, statement(records)?, proof, check_wiring).map_err(Error::Proof)
}

fn read_proof(
    shape: schedule::Preflight,
    d: Digest,
    proof: &[u8],
    check_wiring: bool,
) -> Result<verifier::Read, String> {
    let n = shape.count;
    let p = shape.padded;
    let bits = shape.depth;
    let mu = shape.stack_log;
    let tables = stack::constraint_tables();
    let layout = stack::Layout::new(&tables);
    let mut tr = Transcript::new_checked_inner(proof, IV, d);
    fn step<T>(v: Result<T, VerifierError>, label: &str) -> Result<T, String> {
        v.map_err(|e| format!("{label} {e:?}"))
    }
    if step(tr.next_scalars(4), "shape")? != [n, bits, 1, 1].map(|v| convert_scalar(field_from_usize(v))) {
        return Err("shape".into());
    }
    let root = step(tr.next_scalars(2), "root")?;
    let root = Digest::from_halves(root[0], root[1]);
    step(
        tr.grind_check(schedule::OUT_OF_DOMAIN_GRIND as u32),
        "out-of-domain evaluation",
    )?;
    let out_of_domain_point = tr.samples(mu);
    let out_of_domain_value = step(tr.next_scalar(), "out-of-domain evaluation")?;
    let (beta, leaves) = step(product::verify(&mut tr, p), "product sumcheck")?;
    let opens = step(
        row::verify(&mut tr, p, &tables, &layout, beta, leaves),
        "row constraint sumcheck",
    )?;
    let instance_grind = verifier::grinding_bits((bits + 7) as u128);
    step(tr.grind_check(instance_grind), "Keccak instance")?;
    let inst = tr.samples(bits + 7);
    let out = step(tr.next_scalars(25), "output")?;
    let shape_keccak = verifier::keccak::KeccakShape {
        log_steps: bits + 7,
        depth: 12,
    };
    let result = step(
        verifier::verify_inner_keccak(&mut tr, shape_keccak, &inst, &out),
        "Keccak",
    )?;
    let (mid, word) = result.outputs.unwrap();
    let inst = inst.into_iter().map(convert_scalar).collect::<Vec<_>>();
    let out = out.into_iter().map(convert_scalar).collect::<Vec<_>>();
    let mid = mid.into_iter().map(convert_scalar).collect::<Vec<_>>();
    let boundary = (0..4)
        .map(|family| {
            let f = Family::new(bits, family);
            f.verify(&mut tr)
                .map(|claim| Boundary::new(family, claim))
                .map_err(|e| format!("{} {e}", CIRCUIT_NAMES[family]))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let c = linear::Claims {
        n,
        p,
        tables: &tables,
        layout: &layout,
        d,
        opens: &opens,
        boundary: &boundary,
        inst: &inst,
        out: &out,
        mid: &mid,
        word: convert_scalar(word),
    };
    let (ra, sa) = step(linear::read(&mut tr, &c, check_wiring), "linear wiring sumcheck")?;
    let (ta, wa) = step(
        verifier::ring_switch(
            ra.into_iter().map(convert_scalar).collect(),
            &sa.into_iter().map(convert_scalar).collect::<Vec<_>>(),
            &mut tr,
        ),
        "ring A",
    )?;
    let (pb, sb) = result.inputs;
    let (tb, wb) = step(verifier::ring_switch(pb, &sb, &mut tr), "ring B")?;
    let wb = move |x: &[verifier::E]| {
        let (lo, hi) = x.split_at(bits + 13);
        hi.iter().fold(wb(lo), |v, &b| v * (verifier::E::ONE + b))
    };
    let lambda = tr.sample();
    let lambda2 = lambda * lambda;
    let cfg = shape.whir_config();
    let lanes = (stack::WORDS * p).div_ceil(1 << shape.levels[0].columns);
    let weight = |point: &[verifier::E]| {
        wb(point) + lambda * wa(point) + lambda2 * verifier::eq_eval(&out_of_domain_point, point)
    };
    step(
        verifier::verify_checked_whir(
            &mut tr,
            mu,
            lanes,
            &cfg,
            tb + lambda * ta + lambda2 * out_of_domain_value,
            root,
            &weight,
        ),
        "WHIR",
    )?;
    step(tr.finish(), "trailing proof data")
}

/// Prove an ordered batch of encoded keys, 32-byte messages and signatures.
/// Supply the memory budget available to this prover.
pub fn prove(inputs: &[[u8; crate::SIGNED_RECORD_BYTES]], available_bytes: usize) -> Result<Vec<u8>, Error> {
    let shape = schedule::preflight(inputs.len())?;
    shape.check_prover_memory(available_bytes)?;
    let b = build(inputs, shape)?;
    let n = b.n;
    let p = b.p;
    let bits = p.ilog2() as usize;
    let mut ps = stable_primitives::transcript::ProverState::new(IV.words(), b.digest.words());
    ps.add_scalars(&[field_from_usize(n), field_from_usize(bits), F128::ONE, F128::ONE]);
    let committed = pcs::commit(&mut ps, &b.stack, stack::WORDS * p, shape);
    let (beta, leaves) = product::prove(&mut ps, &b);
    let opens = row::prove(&mut ps, &b, beta, leaves);
    ps.grind(verifier::grinding_bits((bits + 7) as u128));
    let inst = ps.sample_vec(bits + 7);
    let pos_weights = stable_primitives::multilinear::eq_table_serial(&inst[..bits]);
    let slot_weights = stable_primitives::multilinear::eq_table_serial(&inst[bits..]);
    use stable_primitives::field::{F64, F128Unreduced};
    let out = parallel::fold_reduce(
        p,
        || [F128Unreduced::ZERO; 25],
        |total, i| {
            let mut lanes = [F128Unreduced::ZERO; 25];
            for (row, &weight) in b.positions[i].permutations.outputs.iter().zip(&slot_weights) {
                for (v, &word) in lanes.iter_mut().zip(row) {
                    *v ^= weight.mul_base_unreduced(F64(word));
                }
            }
            for (dest, lane) in total.iter_mut().zip(lanes) {
                *dest ^= pos_weights[i].mul_unreduced(lane.reduce());
            }
        },
        |a, b| std::array::from_fn(|l| a[l] ^ b[l]),
    )
    .map(F128Unreduced::reduce);
    ps.add_scalars(&out);
    let mut ps: experimental_primitives::transcript::ProverState = ps.retype();
    let words = stable_primitives::cast_slice::<_, u64>(&b.stack[..8192 * p]);
    let k = b.keccak.prove(
        &mut ps,
        experimental_primitives::cast_slice(words),
        &experimental_keccak_gkr::OutputClaim {
            instance: inst.iter().copied().map(convert_scalar).collect(),
            lanes: out.map(convert_scalar),
        },
    );
    drop(b.keccak);
    let input_slices = k.inputs.slices.try_into().expect("64 Keccak input slices");
    let output = k.outputs.expect("committed Keccak segment output");
    let mid: Vec<_> = output.point.into_iter().map(convert_scalar).collect();
    let word = convert_scalar(output.value);
    let mut boundary = Vec::with_capacity(4);
    for family in 0..4 {
        let f = Family::new(bits, family);
        let row = |v: usize| {
            let w = &b.positions[v % p];
            let index = v / p;
            if family == 3 {
                stack::pointwise(w, index % 256, index / 256)
            } else {
                let pi = stack::FAMILIES[family][index / 1024];
                let mut words = [0; 12];
                words[..7].copy_from_slice(&stack::butterfly(w, pi, index / 128 % 8, index % 128));
                words
            }
        };
        let claim = f.prove(&mut ps, row);
        boundary.push(Boundary::new(family, claim));
    }
    drop(b.positions);
    let mut ps: stable_primitives::transcript::ProverState = ps.retype();
    let c = linear::Claims {
        n,
        p,
        tables: &b.tables,
        layout: &b.layout,
        d: b.digest,
        opens: &opens,
        boundary: &boundary,
        inst: &inst,
        out: &out,
        mid: &mid,
        word,
    };
    let (ra, sa) = linear::prove(&mut ps, &c, &b.stack);
    let keccak_input = k.inputs.point.into_iter().map(convert_scalar).collect();
    Ok(committed.open(ps, b.stack, ra, sa, keccak_input, input_slices, shape))
}

#[cfg(test)]
mod tests;
