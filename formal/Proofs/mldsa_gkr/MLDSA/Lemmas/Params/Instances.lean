module

public import MLDSA.Lemmas.Params.Norm
public import MLDSA.Lemmas.Params.Rounding
public import MLDSA.Lemmas.Params.Hint
public import MLDSA.Lemmas.Params.Sampling

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec

-- Use the actual theorem types, including all hypotheses, on both sides of each equivalence.

-- Rounding, Table 1 and Algorithms 36.1–8, 37–39 and 40.1–5.
theorem rounding_sizes_p44 : type_of% (rounding_sizes p44 admissible44) :=
  rounding_sizes p44 admissible44
theorem rounding_sizes_p65 : type_of% (rounding_sizes p65 admissible65) :=
  rounding_sizes p65 admissible65
theorem rounding_sizes_p87 : type_of% (rounding_sizes p87 admissible87) :=
  rounding_sizes p87 admissible87

theorem decompose_constraints_p44 :
    (type_of% (decompose_constraints p44 admissible44)) ↔
    (type_of% Rounding.decompose_constraints) :=
  Iff.rfl
theorem decompose_constraints_p65 : type_of% (decompose_constraints p65 admissible65) :=
  decompose_constraints p65 admissible65
theorem decompose_constraints_p87 : type_of% (decompose_constraints p87 admissible87) :=
  decompose_constraints p87 admissible87

theorem decompose_exception_p44 : type_of% (decompose_exception p44 admissible44) :=
  decompose_exception p44 admissible44
theorem decompose_exception_p65 : type_of% (decompose_exception p65 admissible65) :=
  decompose_exception p65 admissible65
theorem decompose_exception_p87 : type_of% (decompose_exception p87 admissible87) :=
  decompose_exception p87 admissible87

theorem decompose_tie_p44 : type_of% (decompose_tie p44 admissible44) :=
  decompose_tie p44 admissible44
theorem decompose_tie_p65 : type_of% (decompose_tie p65 admissible65) :=
  decompose_tie p65 admissible65
theorem decompose_tie_p87 : type_of% (decompose_tie p87 admissible87) :=
  decompose_tie p87 admissible87

theorem decompose_unique_p44 :
    (type_of% (decompose_unique p44 admissible44)) ↔
    (type_of% Rounding.decompose_unique) :=
  Iff.rfl
theorem decompose_unique_p65 : type_of% (decompose_unique p65 admissible65) :=
  decompose_unique p65 admissible65
theorem decompose_unique_p87 : type_of% (decompose_unique p87 admissible87) :=
  decompose_unique p87 admissible87

theorem useHint_unique_p44 :
    (type_of% (useHint_unique p44 admissible44)) ↔
    (type_of% Rounding.useHint_unique) :=
  Iff.rfl
theorem useHint_unique_p65 : type_of% (useHint_unique p65 admissible65) :=
  useHint_unique p65 admissible65
theorem useHint_unique_p87 : type_of% (useHint_unique p87 admissible87) :=
  useHint_unique p87 admissible87

theorem wrap_up_p44 : type_of% (wrap_up p44 admissible44) :=
  wrap_up p44 admissible44
theorem wrap_up_p65 : type_of% (wrap_up p65 admissible65) :=
  wrap_up p65 admissible65
theorem wrap_up_p87 : type_of% (wrap_up p87 admissible87) :=
  wrap_up p87 admissible87

theorem wrap_down_p44 : type_of% (wrap_down p44 admissible44) :=
  wrap_down p44 admissible44
theorem wrap_down_p65 : type_of% (wrap_down p65 admissible65) :=
  wrap_down p65 admissible65
theorem wrap_down_p87 : type_of% (wrap_down p87 admissible87) :=
  wrap_down p87 admissible87

theorem useHint_range_p44 : type_of% (useHint_range p44 admissible44) :=
  useHint_range p44 admissible44
theorem useHint_range_p65 : type_of% (useHint_range p65 admissible65) :=
  useHint_range p65 admissible65
theorem useHint_range_p87 : type_of% (useHint_range p87 admissible87) :=
  useHint_range p87 admissible87

theorem adjacent_p44 : type_of% (adjacent p44 admissible44) :=
  adjacent p44 admissible44
theorem adjacent_p65 : type_of% (adjacent p65 admissible65) :=
  adjacent p65 admissible65
theorem adjacent_p87 : type_of% (adjacent p87 admissible87) :=
  adjacent p87 admissible87

theorem useHint_makeHint_p44 : type_of% (useHint_makeHint p44 admissible44) :=
  useHint_makeHint p44 admissible44
theorem useHint_makeHint_p65 : type_of% (useHint_makeHint p65 admissible65) :=
  useHint_makeHint p65 admissible65
theorem useHint_makeHint_p87 : type_of% (useHint_makeHint p87 admissible87) :=
  useHint_makeHint p87 admissible87

theorem useHint_bound_p44 : type_of% (useHint_bound p44 admissible44) :=
  useHint_bound p44 admissible44
theorem useHint_bound_p65 : type_of% (useHint_bound p65 admissible65) :=
  useHint_bound p65 admissible65
theorem useHint_bound_p87 : type_of% (useHint_bound p87 admissible87) :=
  useHint_bound p87 admissible87

-- Encoding, Table 1 and Algorithms 16.1–5, 17.1–5, 18.1–6, 19.1–6, 22–23.1–5, 26–27.1–6 and 28.1–5.
theorem key_signature_sizes_p44 : type_of% (key_signature_sizes p44 admissible44) :=
  key_signature_sizes p44 admissible44
theorem key_signature_sizes_p65 : type_of% (key_signature_sizes p65 admissible65) :=
  key_signature_sizes p65 admissible65
theorem key_signature_sizes_p87 : type_of% (key_signature_sizes p87 admissible87) :=
  key_signature_sizes p87 admissible87

theorem w1_width_p44 : type_of% (w1_width p44 admissible44) :=
  w1_width p44 admissible44
theorem w1_width_p65 : type_of% (w1_width p65 admissible65) :=
  w1_width p65 admissible65
theorem w1_width_p87 : type_of% (w1_width p87 admissible87) :=
  w1_width p87 admissible87

theorem w1Encode_size_p44 : type_of% (w1Encode_size p44 admissible44) :=
  w1Encode_size p44 admissible44
theorem w1Encode_size_p65 : type_of% (w1Encode_size p65 admissible65) :=
  w1Encode_size p65 admissible65
theorem w1Encode_size_p87 : type_of% (w1Encode_size p87 admissible87) :=
  w1Encode_size p87 admissible87

theorem w1Encode_injective_p44 : type_of% (w1Encode_injective p44 admissible44) :=
  w1Encode_injective p44 admissible44
theorem w1Encode_injective_p65 : type_of% (w1Encode_injective p65 admissible65) :=
  w1Encode_injective p65 admissible65
theorem w1Encode_injective_p87 : type_of% (w1Encode_injective p87 admissible87) :=
  w1Encode_injective p87 admissible87

theorem z_width_p44 : type_of% (z_width p44 admissible44) :=
  z_width p44 admissible44
theorem z_width_p65 : type_of% (z_width p65 admissible65) :=
  z_width p65 admissible65
theorem z_width_p87 : type_of% (z_width p87 admissible87) :=
  z_width p87 admissible87

theorem z_layout_p44 : type_of% (z_layout p44 admissible44) :=
  z_layout p44 admissible44
theorem z_layout_p65 : type_of% (z_layout p65 admissible65) :=
  z_layout p65 admissible65
theorem z_layout_p87 : type_of% (z_layout p87 admissible87) :=
  z_layout p87 admissible87

theorem bitPack_bits_p44 : type_of% (bitPack_bits p44 admissible44) :=
  bitPack_bits p44 admissible44
theorem bitPack_bits_p65 : type_of% (bitPack_bits p65 admissible65) :=
  bitPack_bits p65 admissible65
theorem bitPack_bits_p87 : type_of% (bitPack_bits p87 admissible87) :=
  bitPack_bits p87 admissible87

theorem bitUnpack_bitPack_p44 : type_of% (bitUnpack_bitPack p44 admissible44) :=
  bitUnpack_bitPack p44 admissible44
theorem bitUnpack_bitPack_p65 : type_of% (bitUnpack_bitPack p65 admissible65) :=
  bitUnpack_bitPack p65 admissible65
theorem bitUnpack_bitPack_p87 : type_of% (bitUnpack_bitPack p87 admissible87) :=
  bitUnpack_bitPack p87 admissible87

theorem encodeZ_eq_p44 : type_of% (encodeZ_eq p44 admissible44) :=
  encodeZ_eq p44 admissible44
theorem encodeZ_eq_p65 : type_of% (encodeZ_eq p65 admissible65) :=
  encodeZ_eq p65 admissible65
theorem encodeZ_eq_p87 : type_of% (encodeZ_eq p87 admissible87) :=
  encodeZ_eq p87 admissible87

theorem encodeZ_size_p44 : type_of% (encodeZ_size p44 admissible44) :=
  encodeZ_size p44 admissible44
theorem encodeZ_size_p65 : type_of% (encodeZ_size p65 admissible65) :=
  encodeZ_size p65 admissible65
theorem encodeZ_size_p87 : type_of% (encodeZ_size p87 admissible87) :=
  encodeZ_size p87 admissible87

theorem get_decodeZ_p44 :
    (type_of% (get_decodeZ p44 admissible44)) ↔
    (type_of% ZEncoding.get_decodeZ) :=
  Iff.rfl
theorem get_decodeZ_p65 : type_of% (get_decodeZ p65 admissible65) :=
  get_decodeZ p65 admissible65
theorem get_decodeZ_p87 : type_of% (get_decodeZ p87 admissible87) :=
  get_decodeZ p87 admissible87

theorem decodeZ_inRange_p44 :
    (type_of% (decodeZ_inRange p44 admissible44)) ↔
    (type_of% ZEncoding.decodeZ_inRange) :=
  Iff.rfl
theorem decodeZ_inRange_p65 : type_of% (decodeZ_inRange p65 admissible65) :=
  decodeZ_inRange p65 admissible65
theorem decodeZ_inRange_p87 : type_of% (decodeZ_inRange p87 admissible87) :=
  decodeZ_inRange p87 admissible87

theorem decodeZ_bitUnpack_p44 :
    (type_of% (decodeZ_bitUnpack p44 admissible44)) ↔
    (type_of% ZEncoding.decodeZ_bitUnpack) :=
  Iff.rfl
theorem decodeZ_bitUnpack_p65 : type_of% (decodeZ_bitUnpack p65 admissible65) :=
  decodeZ_bitUnpack p65 admissible65
theorem decodeZ_bitUnpack_p87 : type_of% (decodeZ_bitUnpack p87 admissible87) :=
  decodeZ_bitUnpack p87 admissible87

theorem decode_encodeZ_p44 : type_of% (decode_encodeZ p44 admissible44) :=
  decode_encodeZ p44 admissible44
theorem decode_encodeZ_p65 : type_of% (decode_encodeZ p65 admissible65) :=
  decode_encodeZ p65 admissible65
theorem decode_encodeZ_p87 : type_of% (decode_encodeZ p87 admissible87) :=
  decode_encodeZ p87 admissible87

theorem encode_decodeZ_p44 : type_of% (encode_decodeZ p44 admissible44) :=
  encode_decodeZ p44 admissible44
theorem encode_decodeZ_p65 : type_of% (encode_decodeZ p65 admissible65) :=
  encode_decodeZ p65 admissible65
theorem encode_decodeZ_p87 : type_of% (encode_decodeZ p87 admissible87) :=
  encode_decodeZ p87 admissible87

theorem decodeZ_bijective_p44 : type_of% (decodeZ_bijective p44 admissible44) :=
  decodeZ_bijective p44 admissible44
theorem decodeZ_bijective_p65 : type_of% (decodeZ_bijective p65 admissible65) :=
  decodeZ_bijective p65 admissible65
theorem decodeZ_bijective_p87 : type_of% (decodeZ_bijective p87 admissible87) :=
  decodeZ_bijective p87 admissible87

-- Norm, Table 1 and Algorithm 8.13.
theorem integer_norm_iff_coeff_bound_p44 :
    (type_of% (integer_norm_iff_coeff_bound p44 admissible44)) ↔
    (type_of% ZEncoding.integer_norm_iff_coeff_bound) :=
  Iff.rfl
theorem integer_norm_iff_coeff_bound_p65 : type_of% (integer_norm_iff_coeff_bound p65 admissible65) :=
  integer_norm_iff_coeff_bound p65 admissible65
theorem integer_norm_iff_coeff_bound_p87 : type_of% (integer_norm_iff_coeff_bound p87 admissible87) :=
  integer_norm_iff_coeff_bound p87 admissible87

theorem centered_z_p44 :
    (type_of% (centered_z p44 admissible44)) ↔
    (type_of% ZEncoding.centered_z) :=
  Iff.rfl
theorem centered_z_p65 : type_of% (centered_z p65 admissible65) :=
  centered_z p65 admissible65
theorem centered_z_p87 : type_of% (centered_z p87 admissible87) :=
  centered_z p87 admissible87

theorem vectorInfinityNorm_toRq_p44 :
    (type_of% (vectorInfinityNorm_toRq p44 admissible44)) ↔
    (type_of% ZEncoding.vectorInfinityNorm_toRq) :=
  Iff.rfl
theorem vectorInfinityNorm_toRq_p65 : type_of% (vectorInfinityNorm_toRq p65 admissible65) :=
  vectorInfinityNorm_toRq p65 admissible65
theorem vectorInfinityNorm_toRq_p87 : type_of% (vectorInfinityNorm_toRq p87 admissible87) :=
  vectorInfinityNorm_toRq p87 admissible87

theorem residue_norm_iff_coeff_bound_p44 :
    (type_of% (residue_norm_iff_coeff_bound p44 admissible44)) ↔
    (type_of% ZEncoding.residue_norm_iff_coeff_bound) :=
  Iff.rfl
theorem residue_norm_iff_coeff_bound_p65 : type_of% (residue_norm_iff_coeff_bound p65 admissible65) :=
  residue_norm_iff_coeff_bound p65 admissible65
theorem residue_norm_iff_coeff_bound_p87 : type_of% (residue_norm_iff_coeff_bound p87 admissible87) :=
  residue_norm_iff_coeff_bound p87 admissible87

-- HintDecoder, Table 1 and Algorithm 21.1–20.
theorem Hints.unpack_eq_p44 : type_of% (Hints.unpack_eq p44 admissible44) :=
  Hints.unpack_eq p44 admissible44
theorem Hints.unpack_eq_p65 : type_of% (Hints.unpack_eq p65 admissible65) :=
  Hints.unpack_eq p65 admissible65
theorem Hints.unpack_eq_p87 : type_of% (Hints.unpack_eq p87 admissible87) :=
  Hints.unpack_eq p87 admissible87

-- Hint, Table 1 and Algorithms 20.1–12 and 21.1–20.
theorem hint_unpacked_p44 : type_of% (hint_unpacked p44 admissible44) :=
  hint_unpacked p44 admissible44
theorem hint_unpacked_p65 : type_of% (hint_unpacked p65 admissible65) :=
  hint_unpacked p65 admissible65
theorem hint_unpacked_p87 : type_of% (hint_unpacked p87 admissible87) :=
  hint_unpacked p87 admissible87

theorem hint_canonical_p44 : type_of% (hint_canonical p44 admissible44) :=
  hint_canonical p44 admissible44
theorem hint_canonical_p65 : type_of% (hint_canonical p65 admissible65) :=
  hint_canonical p65 admissible65
theorem hint_canonical_p87 : type_of% (hint_canonical p87 admissible87) :=
  hint_canonical p87 admissible87

theorem hint_roundtrip_p44 : type_of% (hint_roundtrip p44 admissible44) :=
  hint_roundtrip p44 admissible44
theorem hint_roundtrip_p65 : type_of% (hint_roundtrip p65 admissible65) :=
  hint_roundtrip p65 admissible65
theorem hint_roundtrip_p87 : type_of% (hint_roundtrip p87 admissible87) :=
  hint_roundtrip p87 admissible87

theorem hint_injective_p44 : type_of% (hint_injective p44 admissible44) :=
  hint_injective p44 admissible44
theorem hint_injective_p65 : type_of% (hint_injective p65 admissible65) :=
  hint_injective p65 admissible65
theorem hint_injective_p87 : type_of% (hint_injective p87 admissible87) :=
  hint_injective p87 admissible87

-- Sampling, Table 1 and Algorithm 29.1–14.
theorem sign_bits_p44 : type_of% (sign_bits p44 admissible44) :=
  sign_bits p44 admissible44
theorem sign_bits_p65 : type_of% (sign_bits p65 admissible65) :=
  sign_bits p65 admissible65
theorem sign_bits_p87 : type_of% (sign_bits p87 admissible87) :=
  sign_bits p87 admissible87

theorem sampleInBall_eq_p44 : type_of% (sampleInBall_eq p44 admissible44) :=
  sampleInBall_eq p44 admissible44
theorem sampleInBall_eq_p65 : type_of% (sampleInBall_eq p65 admissible65) :=
  sampleInBall_eq p65 admissible65
theorem sampleInBall_eq_p87 : type_of% (sampleInBall_eq p87 admissible87) :=
  sampleInBall_eq p87 admissible87

theorem sampleInBall_step_p44 : type_of% (sampleInBall_step p44 admissible44) :=
  sampleInBall_step p44 admissible44
theorem sampleInBall_step_p65 : type_of% (sampleInBall_step p65 admissible65) :=
  sampleInBall_step p65 admissible65
theorem sampleInBall_step_p87 : type_of% (sampleInBall_step p87 admissible87) :=
  sampleInBall_step p87 admissible87

theorem sampleInBall_weight_p44 : type_of% (sampleInBall_weight p44 admissible44) :=
  sampleInBall_weight p44 admissible44
theorem sampleInBall_weight_p65 : type_of% (sampleInBall_weight p65 admissible65) :=
  sampleInBall_weight p65 admissible65
theorem sampleInBall_weight_p87 : type_of% (sampleInBall_weight p87 admissible87) :=
  sampleInBall_weight p87 admissible87

end MLDSA.Lemmas.Parametric
