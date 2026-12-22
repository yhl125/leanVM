import LeanVM.Prover.Mle
import LeanVM.Prover.Sumcheck

namespace MldsaGkr.Prover.Rows
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover
open Finset

/-- Lagrange factors on five distinct polynomial-basis words, independent of the tape. -/
private def factors : List Nat → List E
  | [] => [1]
  | i :: is => mulLine (-eOfNat i) 1 (factors is)

private def basis (i : Nat) := factors ((List.range 5).erase i)

def quartic (f : E → E) : List E :=
  sumCoeffs 5 5 fun i =>
    let q := basis i
    scaleCoeffs (f (eOfNat i) * (polyEval q (eOfNat i))⁻¹) q

private theorem nodes : Function.Injective (fun i : Fin 5 => eOfNat i.val) := by
  have h : ∀ i j : Fin 5, eOfNat i.val = eOfNat j.val → i = j := by decide
  exact fun i j => h i j

private theorem factors_zero (is : List Nat) (h : ∀ i ∈ is, i < 5) (j : Fin 5) :
    polyEval (factors is) (eOfNat j.val) = 0 ↔ j.val ∈ is := by
  induction is with
  | nil => simp [factors, polyEval]
  | cons i is ih =>
    have eq : eOfNat j.val = eOfNat i ↔ j.val = i :=
      ⟨fun e => congrArg Fin.val (nodes (a₁ := j) (a₂ := ⟨i,h i List.mem_cons_self⟩) e),
       fun e => congrArg eOfNat e⟩
    rw [factors, polyEval_mulLine, one_mul, add_comm, ← sub_eq_add_neg, mul_eq_zero,
      sub_eq_zero, eq, ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), List.mem_cons]

private theorem basis_zero (i : Nat) (j : Fin 5) :
    polyEval (basis i) (eOfNat j.val) = 0 ↔ j.val ≠ i := by
  rw [basis, factors_zero _ (fun _ h => List.mem_range.mp (List.mem_of_mem_erase h))]
  by_cases e : j.val = i
  · subst i
    simp [(List.nodup_range (n := 5)).not_mem_erase]
  · rw [List.mem_erase_of_ne e]
    simp [e, j.isLt]

theorem quartic_length (f : E → E) : (quartic f).length = 5 := by
  have len (is : List Nat) : (factors is).length = is.length + 1 := by
    induction is <;> simp [factors, length_mulLine, *]
  apply length_sumCoeffs
  intro i hi
  rw [length_scaleCoeffs, basis, len, List.length_erase_of_mem (List.mem_range.mpr hi),
    List.length_range]

private theorem at_node (f : E → E) (j : Fin 5) :
    polyEval (quartic f) (eOfNat j.val) = f (eOfNat j.val) := by
  rw [quartic, polyEval_sumCoeffs_eq, sum_eq_single_of_mem j.val (mem_range.mpr j.isLt)]
  · rw [polyEval_scaleCoeffs, mul_assoc, inv_mul_cancel₀ (mt (basis_zero j.val j).mp (not_not.mpr rfl)),
      mul_one]
  · intro i _ hi
    rw [polyEval_scaleCoeffs, (basis_zero i j).mpr (Ne.symm hi), mul_zero]

theorem quartic_eval (f : E → E) (q : Polynomial E) (deg : q.natDegree ≤ 4)
    (hf : ∀ x, f x = q.eval x) (x : E) : polyEval (quartic f) x = q.eval x := by
  have e : polyOfList (quartic f) = q := by
    refine Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ nodes (fun j => ?_) ?_
    · rw [eval_polyOfList, at_node, hf]
    · have h := natDegree_polyOfList (quartic f)
      rw [quartic_length] at h
      rw [Fintype.card_fin]
      omega
  rw [← eval_polyOfList, e]

end MldsaGkr.Prover.Rows
