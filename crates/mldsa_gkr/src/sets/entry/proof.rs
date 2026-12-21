use super::{Shape, gkr::Family, linear, preflight, product, profile, row};
use crate::{
    Error,
    boundary::Boundary,
    common::{field_from_usize, to_scalar},
    pcs,
    set_linear::Map,
    sets::{self, Set},
};
use primitives::field::F192;
use verifier::{Digest, Transcript, VerifierError};

const CIRCUIT_NAMES: [&str; 4] = [
    "sixteen-slot forward NTT",
    "eight-slot forward NTT",
    "single-polynomial forward NTT",
    "pointwise multiplication",
];

pub(super) fn read_proof(
    request: Shape,
    d: Digest,
    proof: &[u8],
    check_wiring: bool,
) -> Result<verifier::Read, String> {
    let shape = request.inner;
    let set = request.set;
    let n = shape.count;
    let p = shape.padded;
    let bits = shape.depth;
    let mu = shape.stack_log;
    let layout = sets::pack::Layout::new(set);
    let map = Map::new(set, &layout);
    let slot_bits = set.params().slots.ilog2() as usize;
    let mut tr = Transcript::new(proof, request.iv(), d, true);
    fn step<T>(v: Result<T, VerifierError>, label: &str) -> Result<T, String> {
        v.map_err(|e| format!("{label} {e:?}"))
    }
    if step(tr.next_scalars(4), "shape")? != [n, bits, 1, 1].map(|v| to_scalar(field_from_usize(v)))
    {
        return Err("shape".into());
    }
    let root = step(tr.next_digest(), "root")?;
    let out_of_domain_point = tr.samples(mu);
    let out_of_domain_value = step(tr.next_scalar(), "out-of-domain evaluation")?;
    let (beta, leaves) = step(
        product::verify(&mut tr, p, map.factors()),
        "product sumcheck",
    )?;
    let opens = step(
        row::verify(set, &mut tr, p, &layout, beta, leaves),
        "row constraint sumcheck",
    )?;
    let inst = tr.samples(bits + slot_bits);
    let out = step(tr.next_scalars(25), "output")?;
    let shape_keccak = verifier::keccak::KeccakShape {
        log_steps: bits + slot_bits,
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
            let f = Family::new(set, bits, family);
            f.verify(&mut tr)
                .map(|claim| Boundary::new(family, claim))
                .map_err(|e| format!("{} {e}", CIRCUIT_NAMES[family]))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let c = linear::Claims {
        n,
        p,
        set,
        map: &map,
        d,
        opens: &opens,
        boundary: &boundary,
        inst: &inst,
        out: &out,
    };
    let (ra, sa) = step(
        linear::read(&mut tr, &c, check_wiring),
        "linear wiring sumcheck",
    )?;
    let (ta, wa) = verifier::ring_switch(
        ra.into_iter().map(to_scalar).collect(),
        &sa.into_iter().map(to_scalar).collect::<Vec<_>>(),
        &mut tr,
    );
    let (tb, wb) = verifier::ring_switch(pb, &sb, &mut tr);
    let wb = move |x: &[verifier::E]| {
        let (lo, hi) = x.split_at(bits + slot_bits + 6);
        hi.iter().fold(wb(lo), |v, &b| v * (verifier::E::ONE + b))
    };
    let lambda = tr.sample();
    let lambda2 = lambda * lambda;
    let cfg = shape.whir_config();
    let lanes = profile(set).lanes;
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
pub fn prove(inputs: &[Signed], available_bytes: usize) -> Result<Vec<u8>, Error> {
    let set = inputs.first().ok_or(Error::BatchSize(0))?.set;
    let request = preflight(set, inputs.len())?;
    if inputs.iter().any(|r| r.set != set) {
        return Err(Error::Record("mixed sets"));
    }
    request.memory(available_bytes, true)?;
    let shape = request.inner;
    let slot_bits = set.params().slots.ilog2() as usize;
    let rows = inputs.iter().map(|r| r.input).collect::<Vec<_>>();
    let b = sets::build(set, &rows).map_err(Error::Record)?;
    let n = b.n;
    let p = shape.padded;
    let bits = p.ilog2() as usize;
    let mut ps =
        fiat_shamir_prover::ProverState::new(request.iv().words(), Digest(b.digest).words());
    ps.add_scalars(&[
        field_from_usize(n),
        field_from_usize(bits),
        F192::ONE,
        F192::ONE,
    ]);
    let committed = pcs::commit(&mut ps, &b.stack, set.params().bits.div_ceil(64) * p, shape);
    let (beta, leaves) = product::prove(&mut ps, &b);
    let opens = row::prove(set, &mut ps, &b, beta, leaves);
    let inst = ps.sample_vec(bits + slot_bits);
    let pos_weights = primitives::multilinear::eq_table_serial(&inst[..bits]);
    let slot_weights = primitives::multilinear::eq_table_serial(&inst[bits..]);
    use primitives::field::{F64, F192Unreduced};
    let out = parallel::fold_reduce(
        p,
        || [F192Unreduced::ZERO; 25],
        |total, i| {
            let mut lanes = [F192Unreduced::ZERO; 25];
            for (row, &weight) in b.positions[i]
                .permutations
                .outputs
                .iter()
                .zip(&slot_weights)
            {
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
    let input = b
        .keccak
        .prove(&mut ps, &b.stack[..64 * set.params().slots * p], &claim);

    let input_slices = input.slices.try_into().expect("64 Keccak input slices");
    let mut boundary = Vec::with_capacity(4);
    for family in 0..4 {
        let f = Family::new(set, bits, family);
        let claim = f.prove(&mut ps, &b);
        boundary.push(Boundary::new(family, claim));
    }
    drop(b.positions);
    drop(b.keccak);
    let c = linear::Claims {
        n,
        p,
        set,
        map: &Map::new(set, &b.layout),
        d: Digest(b.digest),
        opens: &opens,
        boundary: &boundary,
        inst: &inst,
        out: &out,
    };
    let (ra, sa) = linear::prove(&mut ps, &c, &b.stack);
    let keccak_input = input.point;
    let proof = committed.open(ps, b.stack, ra, sa, keccak_input, input_slices, shape);
    if proof.len() > super::MAX_PROOF_BYTES {
        return Err(Error::Resource("proof length"));
    }
    Ok(proof)
}

#[derive(Clone, Copy)]
pub struct Signed<'a> {
    set: Set,
    input: sets::Input<'a>,
    record: crate::Record<'a>,
}
impl<'a> Signed<'a> {
    pub fn parse(set: Set, bytes: &'a [u8]) -> Result<Self, Error> {
        let input = set.signed(bytes).map_err(Error::Record)?;
        let p = set.params();
        let record = super::record(set, &bytes[..64 + 320 * p.k + p.prefix])?;
        Ok(Self { set, input, record })
    }
    pub fn record(self) -> crate::Record<'a> {
        self.record
    }
}
