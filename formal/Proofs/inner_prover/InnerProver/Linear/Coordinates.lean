import InnerProver.Linear.Script
import MldsaGkr.Proof.Protocol.LinearCells

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
open Bridge.Records (Stack)
open Reduction LinearConsistency TerminalDraw Proof.Protocol

variable {p : Nat}

noncomputable def coord (b : Fin 64) (j : Index p) : Bits (roundCount p) :=
  Fin.append ((address 6).symm b) ((address (wordDim p)).symm j)

noncomputable def entry (q : SparseRow E p) (b : Fin 64) (j : Index p) : E :=
  q (some (coord b j))

def stackBit (g : Stack (2^p)) (b : Fin 64) (j : Index p) : E :=
  bitE ((read g j).getLsbD b)

private theorem sum_coords (f : Bits (roundCount p) → E) :
    ∑ a, f a = ∑ b : Fin 64, ∑ j : Index p, f (coord b j) := by
  rw [← (Fin.appendEquiv 6 (wordDim p)).sum_comp,Fintype.sum_prod_type,
    ← (address 6).symm.sum_comp]
  apply sum_congr rfl
  intro b _
  rw [← (address (wordDim p)).symm.sum_comp]
  rfl

theorem lhs_eq (q : SparseRow E p) (g : Stack (2^p)) :
    lhs g q = ∑ b, ∑ j, stackBit g b j * entry q b j := by
  rw [lhs,sum_coords]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  rw [mul_comm,entry,bitTable,coord,low_append,high_append,sliceBit,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

set_option maxRecDepth 4096 in
theorem coefficient_split (q : SparseRow E p) (z r : List E) (hz : z.length = 6)
    (hr : r.length = wordDim p) :
    coefficient (fun i => (z++r).getD i.val 0) q =
      ∑ j : Index p, eqAt r j * ∑ b : Fin 64, eqAt z b * entry q b j := by
  let x := fun i : Fin (roundCount p) => (z++r).getD i.val 0
  have split : List.ofFn x = z ++ r := ofFn_getD (by rw [List.length_append,hz,hr])
  have lo : List.ofFn (lowPart (k := 6) x) = z := by
    have all : List.ofFn x = List.ofFn (lowPart (k := 6) x) ++ List.ofFn (highPart x) := List.ofFn_add
    exact List.append_inj_left (all.symm.trans split) (by rw [List.length_ofFn,hz])
  have hi : List.ofFn (highPart (k := 6) x) = r := by
    have all : List.ofFn x = List.ofFn (lowPart (k := 6) x) ++ List.ofFn (highPart x) := List.ofFn_add
    rw [split,lo] at all
    exact (List.append_cancel_left all).symm
  have hw (b : Fin 64) (j : Index p) : weight x (coord b j) = eqAt z b * eqAt r j := by
    have h : weight x (coord b j) =
        weight (lowPart x) ((address 6).symm b) *
        weight (highPart x) ((address (wordDim p)).symm j) := by
      unfold weight coord
      rw [Fin.prod_univ_add]
      simp only [Fin.append_left,Fin.append_right]
      rfl
    rw [h,weight_eqAt,weight_eqAt,lo,hi,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  change (∑ a, weight x a * q (some a)) = _
  rw [sum_coords,sum_comm]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  rw [hw,entry,mul_comm (eqAt z b),mul_assoc]

noncomputable def project (u : Fin 64 → Index p → E) : SparseRow E p →ₗ[E] E where
  toFun q := ∑ a : Bits (roundCount p),
    u (address 6 (lowPart a)) (address (wordDim p) (highPart a)) * q (some a)
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' _ _ := by simp [mul_left_comm,mul_sum]

theorem project_eq (u : Fin 64 → Index p → E) (q : SparseRow E p) :
    project u q = ∑ b, ∑ j, u b j * entry q b j := by
  simp only [project,LinearMap.coe_mk,AddHom.coe_mk]
  rw [sum_coords]
  simp only [coord,low_append,high_append,Equiv.apply_symm_apply,entry]

theorem project_lit (u : Fin 64 → Index p → E) (v : E) :
    project u (Pi.single none v) = 0 := by simp [project]

local macro "cubeAddr" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.LinearConsistency.Matrix `MldsaGkr.Reduction.LinearConsistency.cubeAddress))

theorem project_cell (u : Fin 64 → Index p → E) (i : Fin (2^p)) (a : Nat) :
    project u (cellRow i a) =
      if h : a/64 < 65536 then u ⟨a%64,by omega⟩ (index i a h) else 0 := by
  unfold cellRow
  split
  · next ha =>
      have e (b : Bits (roundCount p)) :
          (Pi.single (some (cubeAddr i a ha)) 1 : SparseRow E p) (some b) =
          if cubeAddr i a ha = b then 1 else 0 := by simp [Pi.single_apply,eq_comm]
      simp only [project,LinearMap.coe_mk,AddHom.coe_mk,e,mul_ite,mul_one,mul_zero,
        sum_ite_eq,mem_univ,ite_true]
      change u (address 6 (lowPart (coord ⟨a%64,by omega⟩ (index i a ha))))
        (address (wordDim p) (highPart (coord ⟨a%64,by omega⟩ (index i a ha)))) = _
      rw [coord,low_append,high_append,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  · exact map_zero _

end MldsaGkr.Prover.Linear
