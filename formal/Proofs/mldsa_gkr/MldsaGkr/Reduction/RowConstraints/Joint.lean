import MldsaGkr.Reduction.RowConstraints.Polynomial
import MldsaGkr.Reduction.RowConstraints.Boolean

namespace MldsaGkr.Reduction.RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.Records
open MldsaGkr.Reduction.TerminalDraw (Bits)
open MldsaGkr.Reduction.Sumcheck MldsaGkr.Reduction.FixedProjection
open Finset MvPolynomial
noncomputable section
open scoped Classical
set_option maxRecDepth 65536
variable {E : Type*} [Field E] {p : ℕ}

def vertexBody (pr : Prior E p) (g : Stack (2^p)) (b : Bits (dim p)) (q : Item) :=
  body (basisImage pr) (fun t k => eval (vertex b) (committed pr g t k)) q

/-- Coefficient of the joint discrepancy as a polynomial in τ. The PRODUCT
terms use their own fixed points and contribute constants in τ. -/
def discrepancy (pr : Prior E p) (g : Stack (2^p)) : Item → Poly E p
  | .row t w => ∑ b : Bits (dim p), C (vertexBody pr g b (.row t w)) *
      selector t X (fun i => C (vertex b i))
  | .leaf t => C ((∑ b : Bits (dim p), selector t (priorPoint pr t) (vertex b) *
      vertexBody pr g b (.leaf t)) - pr.claimed t)

theorem eval_discrepancy (pr : Prior E p) (g : Stack (2^p)) (τ : Fin (dim p) → E) (q : Item) :
    eval τ (discrepancy pr g q) =
      (∑ b : Bits (dim p), selector q.table (pointFor pr τ q) (vertex b) *
        vertexBody pr g b q) - targetFor pr q := by
  cases q <;> simp [discrepancy, Item.table, pointFor, targetFor, selector, apply_ite (eval τ),
    mul_comm] <;> rfl

theorem sum_discrepancy (pr : Prior E p) (g : Stack (2^p)) (τ : Fin (dim p) → E) (α : E) :
    (powers (fun j => eval τ (discrepancy pr g (item j)))).eval α =
      (∑ b : Bits (dim p), eval (vertex b) (row_table_poly pr g τ α)) - target pr α := by
  simp only [powers_eval, eval_discrepancy, sub_mul, sum_mul, sum_sub_distrib, target, eval_row,
    terminal, RingHom.id_apply, Function.comp_def, vertexBody]
  rw [sum_comm]
  simp only [mul_assoc, mul_comm]

theorem vertex_row [CharP E 2] (pr : Prior E p) (g : Stack (2^p)) (b : Bits (dim p))
    (t : Table) (w : Wire) (hw : w ∈ entries t) :
    vertexBody pr g b (.row t w) =
      bitE (w.bit (rowCol g (posIndex b) t (localRow t b)) (publicBit t (localRow t b))) := by
  unfold vertexBody body
  have h (k : ℕ ⊕ ℕ) : eval (vertex b) (committed pr g t (.wire k)) =
      bitE (bitInput g b t k) := by
    unfold committed
    rw [interpolate_at]
    cases k <;> rfl
  simp_rw [h]
  unfold bitInput
  rw [Wire.value_bit]
  congr 1
  apply w.read_columns t (entry_in_range t w hw)
  intro k hk
  simp [hk, rowCol_eq _ _ _ _ _ hk]

theorem false_coefficient [CharP E 2] (pr : Prior E p) (g : Stack (2^p)) (i : Fin (2^p))
    (t : Table) (bad : ¬ CubeRows g i t) :
    ∃ j, discrepancy pr g (item j) ≠ 0 ∧ (discrepancy pr g (item j)).totalDegree ≤ dim p := by
  unfold CubeRows at bad
  push Not at bad
  obtain ⟨x,_,_,bad⟩ := bad
  rw [rowAt_iff] at bad
  push Not at bad
  obtain ⟨w,hw,fail⟩ := bad
  obtain ⟨j,hj⟩ := indexed_row hw
  refine ⟨j, ?_⟩
  rw [hj]
  constructor
  · have hp : 0 < t.height := by cases t <;> decide
    obtain ⟨a,hr,hi⟩ := covers t _ (Nat.mod_lt x hp) i
    intro e
    have h := eval_discrepancy pr g (vertex a) (.row t w)
    simp only [e, map_zero, Item.table, pointFor, targetFor, sub_zero, selector_vertex, ite_mul,
      one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, vertex_row pr g _ t w hw, hr, hi] at h
    cases v : w.bit (rowCol g i t (x % t.height)) (publicBit t (x % t.height)) <;>
      simp_all
  · apply totalDegree_finsetSum_le
    intro b _
    exact (totalDegree_mul ..).trans (by simpa using total_selector_tau (E := E) t b)

/-- The bad event is equality of the *native Boolean sum* and its PRODUCT target.
The stack, β and six earlier leaf claims are fixed before τ and α. -/
theorem rowConstraints_joint_bad_le [CharP E 2] [Fintype E] [DecidableEq E]
    (pr : Prior E p) (g : Stack (2^p)) (i : Fin (2^p)) (t : Table) (bad : ¬ CubeRows g i t) :
    ((univ.filter (fun z : (Fin (dim p) → E) × E =>
      (∑ b : Bits (dim p), eval (vertex b) (row_table_poly pr g z.1 z.2)) = target pr z.2)).card : ℚ≥0) /
        (Fintype.card E : ℚ≥0)^(dim p + 1) ≤ (dim p + batchDegree : ℕ) / (Fintype.card E : ℚ≥0) := by
  have hc := joint_coeff_bad_le (fun j => discrepancy pr g (item j))
    (false_coefficient pr g i t bad)
  simp only [sum_discrepancy, sub_eq_zero] at hc
  have hq : (0 : ℚ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hq _) hq, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq.le

end
end MldsaGkr.Reduction.RowConstraints
