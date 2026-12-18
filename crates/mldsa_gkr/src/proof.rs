use crate::boundary::Boundary;
use crate::common::{field_from_usize, to_scalar};
use crate::gkr::Family;
use crate::product;
use crate::witness::batch::build;
use crate::{Error, Record, pcs, schedule, statement};
use crate::{linear, row, stack};
use primitives::field::F192;
use verifier::{Digest, Transcript, VerifierError};

const CIRCUIT_NAMES: [&str; 4] = [
    "eight-polynomial forward NTT",
    "four-polynomial forward NTT",
    "single-polynomial forward NTT",
    "pointwise multiplication",
];

pub const IV: Digest = Digest(*b"mldsa/inner/e192/plain-whir/v1\0\0");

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
    let mut tr = Transcript::new(proof, IV, d, true);
    fn step<T>(v: Result<T, VerifierError>, label: &str) -> Result<T, String> {
        v.map_err(|e| format!("{label} {e:?}"))
    }
    if step(tr.next_scalars(4), "shape")? != [n, bits, 1, 1].map(|v| to_scalar(field_from_usize(v))) {
        return Err("shape".into());
    }
    let root = step(tr.next_digest(), "root")?;
    let out_of_domain_point = tr.samples(mu);
    let out_of_domain_value = step(tr.next_scalar(), "out-of-domain evaluation")?;
    let (beta, leaves) = step(product::verify(&mut tr, p), "product sumcheck")?;
    let opens = step(
        row::verify(&mut tr, p, &tables, &layout, beta, leaves),
        "row constraint sumcheck",
    )?;
    let inst = tr.samples(bits + 7);
    let out = step(tr.next_scalars(25), "output")?;
    let shape_keccak = verifier::keccak::KeccakShape {
        log_steps: bits + 7,
        depth: 12,
    };
    let (pb, sb) = step(
        verifier::verify_checked_keccak_lanes(&mut tr, shape_keccak, &inst, &out),
        "Keccak",
    )?;
    let inst = inst.into_iter().map(F192::from).collect::<Vec<_>>();
    let out = out.into_iter().map(F192::from).collect::<Vec<_>>();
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
    };
    let (ra, sa) = step(linear::read(&mut tr, &c, check_wiring), "linear wiring sumcheck")?;
    let (ta, wa) = verifier::ring_switch(
        ra.into_iter().map(to_scalar).collect(),
        &sa.into_iter().map(to_scalar).collect::<Vec<_>>(),
        &mut tr,
    );
    let (tb, wb) = verifier::ring_switch(pb, &sb, &mut tr);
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
    let mut ps = fiat_shamir_prover::ProverState::new(IV.words(), b.digest.words());
    ps.add_scalars(&[field_from_usize(n), field_from_usize(bits), F192::ONE, F192::ONE]);
    let committed = pcs::commit(&mut ps, &b.stack, stack::WORDS * p, shape);
    let (beta, leaves) = product::prove(&mut ps, &b);
    let opens = row::prove(&mut ps, &b, beta, leaves);
    let inst = ps.sample_vec(bits + 7);
    let pos_weights = primitives::multilinear::eq_table_serial(&inst[..bits]);
    let slot_weights = primitives::multilinear::eq_table_serial(&inst[bits..]);
    use primitives::field::{F64, F192Unreduced};
    let out = parallel::fold_reduce(
        p,
        || [F192Unreduced::ZERO; 25],
        |total, i| {
            let mut lanes = [F192Unreduced::ZERO; 25];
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
    .map(F192Unreduced::reduce);
    ps.add_scalars(&out);
    use primitives::multilinear::eq_table;
    let lanes = eq_table(&ps.sample_vec(5));
    let claim = keccak_gkr::OutputClaim {
        instance: inst.clone(),
        weights: (0..1600)
            .map(|j| lanes[j / 64] * F192::new(1 << (j % 64), 0, 0))
            .collect(),
        value: lanes.iter().zip(out).map(|(&w, v)| w * v).sum(),
        block_weights: vec![F192::ZERO; 4096],
    };
    let input = b.keccak.prove(&mut ps, &b.stack[..8192 * p], &claim);
    drop(b.keccak);
    let input_slices = input.slices.try_into().expect("64 Keccak input slices");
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
    let c = linear::Claims {
        n,
        p,
        tables: b.tables,
        layout: b.layout,
        d: b.digest,
        opens: &opens,
        boundary: &boundary,
        inst: &inst,
        out: &out,
    };
    let (ra, sa) = linear::prove(&mut ps, &c, &b.stack);
    let keccak_input = input.point;
    Ok(committed.open(ps, b.stack, ra, sa, keccak_input, input_slices, shape))
}

#[cfg(test)]
mod tests;
