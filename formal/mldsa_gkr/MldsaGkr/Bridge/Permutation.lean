module

public import MldsaGkr.Bridge.Permutation.PermutationSpec
public import MLDSA.Spec.SHAKE
import Clean.Utils.Rotation

namespace MldsaGkr.Bridge.Permutation

open MldsaGkr.PermutationSpec.Parameters MldsaGkr.PermutationSpec.Semantics MldsaGkr.PermutationSpec.Protocol.KeccakGkr
open Specs.Keccak256
private theorem rot_spec (x : UInt64) (n : Fin 64) :
    (Keccak.rot x n.val).toNat = rotLeft64 x.toNat n := by
  rw [rotLeft64_eq_rotRight64, Utils.Rotation.rotRight64_eq_bv_rotate _ x.toNat_lt]
  rw [show x.toNat.toUInt64 = x from UInt64.ofNat_toNat]
  rcases n with ⟨n, hn⟩
  cases n with
  | zero => simp [Keccak.rot, Nat.shiftLeft_eq]
  | succ n =>
    simp only [Keccak.rot, Nat.succ_ne_zero, ↓reduceIte, UInt64.toNat_or,
      UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, BitVec.toNat_rotateRight,
      UInt64.toNat_toBitVec]
    apply Eq.trans (Nat.or_comm _ _)
    congr 2 <;> simp [Fin.neg_def, Nat.toUInt64, show 64 - (63 - n) = n + 1 by lia]

private theorem rot_nat (x : UInt64) (n : Nat) (h : n < 64) :
    (Keccak.rot x n).toNat = rotLeft64 x.toNat ⟨n, h⟩ := rot_spec x ⟨n, h⟩

private theorem not_spec (x : UInt64) : (~~~x).toNat = not64 x.toNat := by
  rw [← UInt64.xor_neg_one, UInt64.toNat_xor]
  rfl

private def encode (a : KeccakState) : Vector Nat 25 :=
  Vector.ofFn fun i => a[i.val / 5 + 5 * (i.val % 5)]!.toNat

private theorem encode_get (a : KeccakState) (i : Nat) (h : i < 25) :
    (encode a)[i] = (Keccak.lane a (i / 5 + 5 * (i % 5))).toNat := by
  have hi : i / 5 + 5 * (i % 5) < 25 := by lia
  simp [encode, Keccak.lane, Array.getD, hi]

private theorem col_get (a : KeccakState) (x : Nat) (hx : x < 5) :
    ((Stage.colV a).toArray.getD x 0).toNat = (thetaC (encode a))[x] := by
  have h : (Stage.colV a).toArray.getD x 0 = (Stage.colV a)[x] := by simp [Array.getD, hx]
  rw [h]
  interval_cases x <;>
    simp only [Stage.colV, Vector.getElem_ofFn, UInt64.toNat_xor, thetaC,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
      encode_get, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod, Nat.reduceAdd]

private theorem theta_spec (a : KeccakState) : encode (Stage.theta a) = theta (encode a) := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp (disch := decide) only [encode_get, Nat.reduceDiv, Nat.reduceMul, Nat.reduceMod,
      Nat.reduceAdd, lane_eq, Stage.theta, Vector.getElem_ofFn, UInt64.toNat_xor, rot_nat,
      col_get, theta, thetaXor, thetaD, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.xor_assoc] <;> rfl

private theorem rhoPi_spec (a : KeccakState) : encode (Stage.rhoPi a) = rhoPi (encode a) := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp (disch := decide) only [encode_get, Stage.lane_rhoPi, rot_nat, rhoPi, piInv,
      keccakRho, List.getD_eq_getElem?_getD, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceDiv, Nat.reduceMul,
      Nat.reduceMod, Nat.reduceAdd] <;> rfl

private theorem chi_spec (a : KeccakState) : encode (Stage.chi a) = chi (encode a) := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp (disch := decide) only [encode_get, lane_eq, Stage.chi, Vector.getElem_ofFn,
      UInt64.toNat_xor, UInt64.toNat_and, not_spec, chi, Vector.getElem_mk, List.getElem_toArray,
      List.getElem_cons_zero, List.getElem_cons_succ, Nat.reduceDiv, Nat.reduceMul,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceSub]

private theorem iota_spec (a : KeccakState) (rc : UInt64) :
    encode (Stage.iota a rc) = iota (encode a) rc := by
  apply Vector.ext
  intro i hi
  interval_cases i <;>
    simp (disch := decide) only [encode_get, lane_eq, Stage.iota, iota, Vector.getElem_set,
      Vector.getElem_setIfInBounds, UInt64.toNat_xor, Nat.reduceDiv, Nat.reduceMul,
      Nat.reduceMod, Nat.reduceAdd, ↓reduceIte] <;> rfl

private theorem encode_round (a : KeccakState) (rc : UInt64) :
    encode (Keccak.round a rc) = keccakRound (encode a) rc := by
  rw [Stage.round_eq, iota_spec, chi_spec, rhoPi_spec, theta_spec, keccakRound]

private theorem encode_rounds (cs : List UInt64) (a : KeccakState) :
    encode (cs.foldl Keccak.round a) = cs.foldl keccakRound (encode a) := by
  induction cs generalizing a with
  | nil => rfl
  | cons c cs ih => rw [List.foldl_cons, List.foldl_cons, ih, encode_round]

private def decode (a : Vector Nat 25) : KeccakState :=
  Vector.ofFn fun i => UInt64.ofNat a[5 * (i.val % 5) + i.val / 5]!

private theorem decode_encode (a : KeccakState) : decode (encode a) = a := by
  apply Vector.ext
  intro i hi
  let j := 5 * (i % 5) + i / 5
  have hj : j < 25 := by dsimp [j]; lia
  have ht : j / 5 + 5 * (j % 5) = i := by dsimp [j]; lia
  simp only [decode, Vector.getElem_ofFn]
  change UInt64.ofNat (encode a)[j]! = a[i]
  rw [getElem!_pos (encode a) j hj, encode_get, ht, lane_eq _ hi, UInt64.ofNat_toNat]

private theorem joined_eq_firstFamily (input : KeccakState) :
    roundsFrom 12 12 (roundsFrom 0 12 input) = MLDSA.Spec.keccakF1600 input := by
  have constants : (keccakRC.drop 0).take 12 ++ (keccakRC.drop 12).take 12 = keccakRC := rfl
  have cleanConstants : roundConstants.toList = keccakRC := rfl
  change _ = decode (keccakPermutation (encode input))
  rw [roundsFrom, roundsFrom, ← List.foldl_append, constants,
    keccakPermutation, ← Vector.foldl_toList, cleanConstants, ← encode_rounds, decode_encode]

/-- Lane words of a segment at local permutation slot `t` in batch position `pos`. -/
@[expose] public def committedState {p : Nat} (stack : Nat → UInt64) (pos : Fin (2 ^ p))
    (t : Fin 128) (segment : Fin 2) : KeccakState :=
  Vector.ofFn fun lane => stack (pos.val + 2 ^ p * (t.val + 128 * (25 * segment.val + lane.val)))

/-- the permutation round equations, conditional on the two pointwise half relations at this slot. -/
public theorem permutation_eq_firstFamily {p : Nat} (stack : Nat → UInt64) (pos : Fin (2 ^ p))
    (t : Fin 128) (output : KeccakState)
    (first : committedState stack pos t 1 = roundsFrom 0 12 (committedState stack pos t 0))
    (second : output = roundsFrom 12 12 (committedState stack pos t 1)) :
    output = MLDSA.Spec.keccakF1600 (committedState stack pos t 0) := by
  rw [second, first, joined_eq_firstFamily]

end MldsaGkr.Bridge.Permutation
