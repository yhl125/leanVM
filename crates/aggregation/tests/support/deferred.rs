use crate::deferred::DeferredBytecodeClaim;
use crate::guest::GuestMode;
use crate::hints::{FORGE, Hints};
use crate::statement::digest_for;
use crate::*;
use isa::Prover;
use lean_vm_core::StableProver;
use lean_vm_core::cpu::{public_input_bytes, to_scalar};
use primitives::field::F128;

#[test]
fn mldsa_deferred_value_is_checked_last() {
    StableProver::init();
    let captured = std::rc::Rc::new(std::cell::RefCell::new(None));
    let sink = captured.clone();
    FORGE.with(|hook| {
        *hook.borrow_mut() = Some(Box::new(move |hints| {
            *sink.borrow_mut() = Some(Hints(hints.0.clone()));
        }))
    });
    let secret = [83; lean_sphincs::SECRET_KEY_LEN];
    let message = [23; 32];
    let (claims, honest, _) = aggregate_mldsa::<StableProver>(
        &[],
        vec![],
        vec![(
            lean_sphincs::key_gen(&secret),
            message,
            lean_sphincs::sign(&secret, &message),
        )],
        None,
        None,
        OutputClaims::All,
        MIN_LOG_INV_RATE,
    )
    .unwrap();
    assert!(honest.verify(&claims));
    let mut hints = captured.take().unwrap();
    let defer = DeferredBytecodeClaim {
        bytecode_value: honest.defer.bytecode_value + F128::ONE,
        ..honest.defer
    };
    *hints.entry_mut("leaf_defer", 0) = vec![defer.bytecode_value];
    let statement = digest_for(GuestMode::Mldsa, &claims, &defer);
    let (proof, _) = StableProver::prove(
        mldsa_guest(),
        &hints.witness(),
        statement.map(|x| to_scalar(&x)),
        MIN_LOG_INV_RATE,
    )
    .unwrap();
    assert!(verifier::verify_execution(mldsa_guest().bytecode(), &public_input_bytes(&statement), &proof).is_ok());
    let changed = AggregateProof {
        defer,
        proof,
        mode: GuestMode::Mldsa,
    };
    assert!(!changed.verify(&claims));
    assert!(
        !AggregateProof::from_mldsa_bytes(&changed.to_bytes())
            .unwrap()
            .verify(&claims)
    );
}
