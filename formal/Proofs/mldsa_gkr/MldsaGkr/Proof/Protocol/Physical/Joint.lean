import MldsaGkr.Proof.Protocol.Joint
import MldsaGkr.Proof.Protocol.Physical.RowBounds
import MldsaGkr.Proof.Protocol.Physical.Product

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open MldsaGkr.Bridge.Sets (Stack position)
open MldsaGkr.Reduction MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front
open VerifierProgram Finset
open scoped ENNReal Classical
noncomputable section

private def point {k : Nat} (xs : List E) (i : Fin k) := xs.getD i.val 0

private theorem point_ofFn {k : Nat} (f : Fin k → E) :
    point (List.ofFn f) = f := by
  funext i
  simp [point, List.getD_eq_getElem?_getD, i.isLt]

set_option maxRecDepth 12000 in
def rowJointSpecAll (p : Params) (hp : Wide p) {d : Nat} (hd : d ≤ 23) (carry : Prop) (pr : Row.Prior (variant p hp) E d)
    (g : Stack (2^d)) :
    Spec (drawJoint (Row.dim (variant p hp) d))
      (fun _ => carry ∨ (∃ i, ¬ Reduction.Sets.Cubes p (position g i)) ∨
        ∃ j, Row.discrepancy (variant p hp) pr g (Row.item (variant p hp) j) ≠ 0 ∧
          (Row.discrepancy (variant p hp) pr g (Row.item (variant p hp) j)).totalDegree ≤ Row.dim (variant p hp) d)
      (fun (xs,a) _ => xs.length = Row.dim (variant p hp) d ∧
        (carry ∨ (∑ b, MvPolynomial.eval (Sumcheck.vertex b)
          (Row.row_table_poly (variant p hp) pr g (point xs) a)) ≠ Row.target (variant p hp) pr a))
      εmsg (rawError (Row.dim (variant p hp) d + Row.batchDegree (variant p hp))) 0 := by
  apply jointSpec
  · apply LeanVM.Protocol.EndToEnd.Sound.div_card_lt_one
    have h : (layout (variant p hp)).rowLog ≤ 15 ∧ Row.batchDegree (variant p hp) ≤ 518 := by
      rcases hp with rfl|rfl <;> decide +kernel
    delta Row.dim
    lia
  rintro (hc | ⟨i,hw⟩ | hw)
  · simp [hc]
  · have raw := Row.rowConstraints_joint_bad_le (variant p hp) pr g i (by simpa only [params_variant] using hw)
    have pos : (0 : ℚ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
    rw [div_le_div_iff₀ (pow_pos pos _) pos, pow_succ, ←mul_assoc,
      mul_le_mul_iff_left₀ pos] at raw
    have count :
      (univ.filter (fun z : (Fin (Row.dim (variant p hp) d) → E) × E =>
        (∑ b, MvPolynomial.eval (Sumcheck.vertex b)
          (Row.row_table_poly (variant p hp) pr g z.1 z.2)) = Row.target (variant p hp) pr z.2)).card ≤
        (Row.dim (variant p hp) d + Row.batchDegree (variant p hp)) * Fintype.card E ^ Row.dim (variant p hp) d := by exact_mod_cast raw
    apply (card_le_card _).trans count
    rintro ⟨xs,a⟩ hm
    simp [point_ofFn] at hm ⊢
    exact hm.2
  · apply (card_le_card _).trans (Sumcheck.joint_coeff_bad_le (fun j => Row.discrepancy (variant p hp) pr g (Row.item (variant p hp) j)) hw)
    rintro ⟨xs,a⟩ hm
    simp [point_ofFn] at hm
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [Row.sum_discrepancy (variant p hp), sub_eq_zero]
    exact hm.2


end
end MldsaGkr.Proof.Protocol.Physical
