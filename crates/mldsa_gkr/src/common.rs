use crate::rows;
use primitives::field::{F64, F192};

pub fn field_from_usize(x: usize) -> F192 {
    F192::new(x as u64, 0, 0)
}
pub fn fold_pair(a: F192, b: F192, r: F192) -> F192 {
    a + r * (a + b)
}
pub fn eval_form(f: &rows::Form, cols: &[F192]) -> F192 {
    f.columns
        .iter()
        .fold(field_from_usize(f.bit as usize), |s, &c| s + cols[c])
}
pub fn stack_bit(stack: &[F64], p: usize, i: usize, o: usize) -> usize {
    ((stack[i + p * (o / 64)].0 >> (o % 64)) & 1) as usize
}

pub fn to_scalar(x: F192) -> verifier::E {
    let [a, b, c] = x.to_limbs();
    verifier::E::new(a, b, c)
}

pub fn transpose_bits(rows: [u64; 8]) -> [u64; 8] {
    let mut out = [0; 64];
    primitives::bits::bit_transpose_64bytes(rows.map(u64::to_le_bytes).as_flattened().try_into().unwrap(), &mut out);
    std::array::from_fn(|i| u64::from_le_bytes(out.as_chunks::<8>().0[i]))
}
