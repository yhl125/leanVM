import MldsaGkr.Proof.Protocol.RowPhysical
import MldsaGkr.Proof.Protocol.Packed
import MldsaGkr.Proof.Protocol.FinalSlices
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency Sumcheck TerminalDraw
open MldsaGkr.Bridge.MatrixRows MldsaGkr.Bridge.Records
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
local macro "cubeAddr" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.LinearConsistency.Matrix `MldsaGkr.Reduction.LinearConsistency.cubeAddress))
local macro "cellValue" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.LinearConsistency.Matrix `MldsaGkr.Reduction.LinearConsistency.cell_value))

def coefficient {p} (x : Fin (roundCount p) → E) : SparseRow E p →ₗ[E] E where
  toFun q := ∑ b, weight x b * q (some b)
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' c q := by simp [mul_left_comm,Finset.mul_sum]

theorem coefficient_eq {p} (x : Fin (roundCount p) → E) (q : SparseRow E p) :
    coefficient x q = MvPolynomial.eval x (interpolate id (fun b => q (some b))) := by
  rw [eval_interpolate]
  exact sum_congr rfl fun _ _ => mul_comm _ _

private theorem cube_address_value {p} (i : Fin (2^p)) (a : Nat) (h : a/64 < 65536) :
    (address (roundCount p) (cubeAddr i a h)).val = a%64 + 64*(i.val+2^p*(a/64)) := by
  have append_addr {m n} (lo : Bits m) (hi : Bits n) :
      (address _ (Fin.append lo hi)).val = (address m lo).val + 2^m * (address n hi).val := by
    simp only [address_val,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Fin.val_castAdd,
      Fin.val_natAdd,pow_add,Finset.mul_sum,mul_ite,mul_zero]
  change (address _ (Fin.append _ _)).val = _
  rw [append_addr,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

theorem cell_coefficient {p} (x : Fin (roundCount p) → E) (i : Fin (2^p)) (a : Nat) :
    coefficient x (cellRow i a) = if a/64 < 65536 then
      eqAt (List.ofFn x) (a%64+64*(i.val+2^p*(a/64))) else 0 := by
  by_cases h : a/64 < 65536
  · simp only [coefficient,LinearMap.coe_mk,AddHom.coe_mk,cellRow,h,dite_true,ite_true]
    have e (b : Bits (roundCount p)) : (Pi.single (some (cubeAddr i a h)) 1 : SparseRow E p) (some b) =
        if cubeAddr i a h = b then 1 else 0 := by simp [Pi.single_apply,eq_comm]
    simp only [e,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,weight_eqAt,cube_address_value]
  · simp [cellRow,h]

def packedWordRow {p} (i : Fin (2^p)) (w : Nat) : SparseRow E p :=
  ∑ j : Fin 64, eOfNat (2^j.val) • cellRow i (64*w+j.val)

theorem word_value {p} (g : Stack (2^p)) (i : Fin (2^p)) (w : Nat) :
    rowValue g (packedWordRow i w) = pinE_embed (localWord g i w) := by
  rw [packedWordRow,map_sum]
  simp only [map_smul,smul_eq_mul,cellValue]
  let a := localWord g i w
  have bits (j : Fin 64) : plane g i (64*w+j.val) = a.toNat.testBit j.val := by
    simp only [plane,Nat.mul_add_div (by decide : 0 < 64),Nat.div_eq_of_lt j.isLt,Nat.add_zero,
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
  simp only [map_smul,map_sum,cellValue,smul_eq_mul]
  apply congrArg (· + openingValue g o)
  simp [rowValue,lhs]

theorem opening_rhs {p} (o : RowOpening) : openingRow (p := p) o none = o.value := by
  have atNone (i : Fin (2^p)) (a : Nat) : (cellRow (E := E) i a) none = 0 := by
    unfold cellRow
    split <;> simp
  simp [openingRow,Finset.sum_apply,Pi.smul_apply,atNone]

end
end MldsaGkr.Proof.Protocol

