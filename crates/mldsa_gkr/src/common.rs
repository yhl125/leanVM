use crate::rows;
use fiat_shamir_prover::Scalar;
use stable_primitives::field::{F64, F128};

pub fn field_from_usize(x: usize) -> F128 {
    F128::new(x as u64, 0)
}
pub fn fold_pair(a: F128, b: F128, r: F128) -> F128 {
    a + r * (a + b)
}
pub fn eval_form(f: &rows::Form, cols: &[F128]) -> F128 {
    f.columns
        .iter()
        .fold(field_from_usize(f.bit as usize), |s, &c| s + cols[c])
}
pub fn stack_bit(stack: &[F64], p: usize, i: usize, o: usize) -> usize {
    ((stack[i + p * (o / 64)].0 >> (o % 64)) & 1) as usize
}

pub fn convert_scalar<From: Scalar, To: Scalar>(value: From) -> To {
    To::from_limbs(value.to_limbs())
}
