import MldsaGkr.Proof.Protocol.Physical.LinearRounds
import MldsaGkr.Proof.Protocol.Physical.Packed
import MldsaGkr.Proof.Protocol.RowColumns
import MldsaGkr.Proof.Protocol.Slices

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Reduction Sumcheck TerminalDraw
open Reduction.FixedProjection (bitE)
open Reduction.LinearConsistency (low_append high_append)
open Bridge.Sets (Stack position bitAt)
open MldsaGkr.Verifier (RowOpening pinE_embed pinE_embed_eq)
open Finset
noncomputable section
open scoped Classical

namespace Linear
/-- The constant coordinate is the public RHS, the other coordinates address
bit planes of the interleaved stack. Addition and scaling act on both. -/
abbrev SparseRow (E : Type*) (p : ℕ) := Option (Bits (roundCount p)) → E

variable {E : Type*} [Field E] {p : ℕ}

def lhs (g : Stack (2^p)) (q : SparseRow E p) :=
  ∑ b, q (some b) * bitTable g b

def rowValue (g : Stack (2^p)) : SparseRow E p →ₗ[E] E where
  toFun q := q none + lhs g q
  map_add' a b := by simp [lhs, add_mul, sum_add_distrib]; ring
  map_smul' w a := by simp [lhs, mul_add, mul_sum, mul_assoc]

def cubeAddress (i : Fin (2^p)) (offset : ℕ) (h : offset/64 < 131072) :
    Bits (roundCount p) :=
  let idx : Fin (2^p * 131072) := ⟨i.val+2^p*(offset/64), calc
    _ < 2^p*(offset/64+1) := by rw [Nat.mul_succ]; lia
    _ ≤ _ := Nat.mul_le_mul_left _ h⟩
  Fin.append ((address 6).symm ⟨offset%64, Nat.mod_lt _ (by decide)⟩)
    ((address (wordDim p)).symm (idx.cast (by simp [wordDim, pow_add, Nat.mul_comm])))

def cellRow (i : Fin (2^p)) (a : ℕ) : SparseRow E p :=
  if h : a/64 < 131072 then Pi.single (some (cubeAddress i a h)) 1 else 0

theorem cell_value (g : Stack (2^p)) (i : Fin (2^p)) (a : ℕ) :
    rowValue g (cellRow (E := E) i a) = bitE (bitAt (position g i) a) := by
  delta bitAt position
  by_cases h : a/64 < 131072
  · have eq (b : Bits (roundCount p)) :
        (Pi.single (some (cubeAddress i a h)) 1 : SparseRow E p) (some b) =
          if cubeAddress i a h = b then 1 else 0 := by
        simp [Pi.single_apply, eq_comm]
    simp only [cellRow,h,dite_eq_left,rowValue,LinearMap.coe_mk,AddHom.coe_mk,lhs,
      Pi.single_eq_of_ne (by simp : none ≠ some (cubeAddress i a h)), zero_add,eq,
      ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    unfold bitTable cubeAddress
    simp [low_append,high_append,sliceBit]
  · simp [cellRow,h,bitE]

def constantRow (v : E) : SparseRow E p := Pi.single none v

theorem constant_value (g : Stack (2^p)) (v : E) :
    rowValue g (constantRow v) = v := by simp [rowValue,constantRow,lhs]

end Linear

open Linear
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr

def openingValue {p} (g : Stack (2^p)) (o : RowOpening) :=
  compactEval o.point o.position (fun i j => FixedProjection.bitE (bitAt (position g i) (o.base+j)))

def coefficient {p} (x : Fin (roundCount p) → E) : SparseRow E p →ₗ[E] E where
  toFun q := ∑ b, weight x b * q (some b)
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' c q := by simp [mul_left_comm,Finset.mul_sum]

theorem coefficient_eq {p} (x : Fin (roundCount p) → E) (q : SparseRow E p) :
    coefficient x q = MvPolynomial.eval x (interpolate id (fun b => q (some b))) := by
  rw [eval_interpolate]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem cube_address_value {p} (i : Fin (2^p)) (a : Nat) (h : a/64 < 131072) :
    (address (roundCount p) (cubeAddress i a h)).val = a%64 + 64*(i.val+2^p*(a/64)) := by
  have append_addr {m n} (lo : Bits m) (hi : Bits n) :
      (address _ (Fin.append lo hi)).val = (address m lo).val + 2^m * (address n hi).val := by
    simp only [address_val,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,
      Fin.val_natAdd,pow_add,Finset.mul_sum,mul_ite,mul_zero]
  change (address _ (Fin.append _ _)).val = _
  rw [append_addr,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem cell_coefficient {p} (x : Fin (roundCount p) → E) (i : Fin (2^p)) (a : Nat) :
    coefficient x (cellRow i a) = if a/64 < 131072 then
      eqAt (List.ofFn x) (a%64+64*(i.val+2^p*(a/64))) else 0 := by
  by_cases h : a/64 < 131072
  · simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,cellRow,h,dite_true,ite_true]
    have e (b : Bits (roundCount p)) : (Pi.single (some (cubeAddress i a h)) 1 : SparseRow E p) (some b) =
        if cubeAddress i a h = b then 1 else 0 := by simp [Pi.single_apply,eq_comm]
    simp only [e,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,weight_eqAt,cube_address_value]
  · simp [cellRow,h]

def packedWordRow {p} (i : Fin (2^p)) (w : Nat) : SparseRow E p :=
  ∑ j : Fin 64, eOfNat (2^j.val) • cellRow i (64*w+j.val)

theorem word_value {p} (g : Stack (2^p)) (i : Fin (2^p)) (w : Nat) :
    rowValue g (packedWordRow i w) = pinE_embed ((position g i w).toBitVec) := by
  rw [packedWordRow,map_sum]
  simp only [map_smul,smul_eq_mul,cell_value]
  let a := (position g i w).toBitVec
  have bits (j : Fin 64) : bitAt (position g i) (64*w+j.val) = a.toNat.testBit j.val := by
    delta bitAt
    simp only [Nat.mul_add_div (by decide : 0 < 64),Nat.div_eq_of_lt j.isLt,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
    rfl
  simp_rw [bits]
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat => eOfNat (2^j) * FixedProjection.bitE (a.toNat.testBit j)) 64]
  rw [pinE_embed_eq]
  have val := packed_bits a.toNat.testBit 64 0
  rw [MLDSA.Lemmas.ZEncoding.bitValue_of_testBit _ _ a.isLt,pow_zero,one_mul] at val
  change _ = eOfNat a.toNat
  simpa only [Nat.zero_add] using val.symm

def openingRow {p} (o : RowOpening) : SparseRow E p :=
  Pi.single none o.value + ∑ i : Fin (2^p), eqAt o.position i •
    ∑ j ∈ range (2^o.point.length), eqAt o.point j • cellRow i (o.base+j)

theorem opening_row_value {p} (g : Stack (2^p)) (o : RowOpening) :
    rowValue g (openingRow o) = o.value + openingValue g o := by
  rw [openingRow,map_add,map_sum]
  simp only [map_smul,map_sum,cell_value,smul_eq_mul]
  apply congrArg (· + openingValue g o)
  simp [rowValue,lhs]

theorem opening_rhs {p} (o : RowOpening) : openingRow (p := p) o none = o.value := by
  have atNone (i : Fin (2^p)) (a : Nat) : (cellRow (E := E) i a) none = 0 := by
    unfold cellRow
    split <;> simp
  simp [openingRow,Finset.sum_apply,Pi.smul_apply,atNone]

end
end MldsaGkr.Proof.Protocol.Physical
