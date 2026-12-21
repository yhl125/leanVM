import MldsaGkr.Proof.Protocol.Physical.RowPolynomial

namespace MldsaGkr.Proof.Protocol.Physical.Row
open MldsaGkr.Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable tables)
open MldsaGkr.Verifier.Sets (params publicBit sources rho tableData)
open MldsaGkr.Bridge.Sets (Stack position)
open MldsaGkr.Reduction.TerminalDraw (Bits address)
open MldsaGkr.Reduction.Sumcheck MldsaGkr.Reduction.FixedProjection
open MldsaGkr.Reduction.RowConstraints (Wire Form Item Inputs Tap degree_product_coordinate
  degree_sum degree_interpolate_one degree_X_le roundDegree)
open Finset MvPolynomial
noncomputable section
open scoped Classical
set_option maxRecDepth 65536

variable (v : Variant)

variable {E : Type*} [Field E] {p : ℕ}

def vertexBody (pr : Prior v E p) (g : Stack (2^p)) (b : Bits (dim v p)) (q : Item) :=
  body v (basisImage v pr) (fun t k => eval (vertex b) (committed v pr g t k)) q

/-- Coefficient of the joint discrepancy as a polynomial in τ. The PRODUCT
terms use their own fixed points and contribute constants in τ. -/
def discrepancy (pr : Prior v E p) (g : Stack (2^p)) : Item → Poly v E p
  | .row t w => ∑ b : Bits (dim v p), C (vertexBody v pr g b (.row t w)) *
      selector v t X (fun i => C (vertex b i))
  | .leaf t => C ((∑ b : Bits (dim v p), selector v t (priorPoint v pr t) (vertex b) *
      vertexBody v pr g b (.leaf t)) - pr.claimed t)

theorem eval_discrepancy (pr : Prior v E p) (g : Stack (2^p)) (τ : Fin (dim v p) → E) (q : Item) :
    eval τ (discrepancy v pr g q) =
      (∑ b : Bits (dim v p), selector v q.table (pointFor v pr τ q) (vertex b) *
        vertexBody v pr g b q) - targetFor v pr q := by
  cases q <;> simp [discrepancy, Item.table, pointFor, targetFor, selector, apply_ite (eval τ),
    mul_comm] <;> rfl

theorem sum_discrepancy (pr : Prior v E p) (g : Stack (2^p)) (τ : Fin (dim v p) → E) (α : E) :
    (powers (fun j => eval τ (discrepancy v pr g (item v j)))).eval α =
      (∑ b : Bits (dim v p), eval (vertex b) (row_table_poly v pr g τ α)) - target v pr α := by
  simp only [powers_eval, eval_discrepancy, sub_mul, sum_mul, sum_sub_distrib, target, eval_row,
    terminal, RingHom.id_apply, Function.comp_def, vertexBody]
  rw [sum_comm]
  simp only [mul_assoc, mul_comm]

theorem vertex_row [CharP E 2] (pr : Prior v E p) (g : Stack (2^p)) (b : Bits (dim v p))
    (t : ConstraintTable) (w : Wire) (hw : w ∈ entries v t) :
    vertexBody v pr g b (.row t w) =
      bitE (w.bit (column v (position g (posIndex v b)) t (localRow v t b)) (publicBit v t (localRow v t b))) := by
  unfold vertexBody body
  have h (k : ℕ ⊕ ℕ) : eval (vertex b) (committed v pr g t (.wire k)) =
      bitE (bitInput v g b t k) := by
    unfold committed
    rw [interpolate_at]
    cases k <;> rfl
  simp_rw [h]
  unfold bitInput
  rw [Wire.value_bit]
  congr 1
  apply read_columns v w t (entry_in_range v t w hw)
  intro k hk
  simp [hk]

theorem false_coefficient [CharP E 2] (pr : Prior v E p) (g : Stack (2^p)) (i : Fin (2^p))
    (bad : ¬ Reduction.Sets.Cubes (params v) (position g i)) :
    ∃ j, discrepancy v pr g (item v j) ≠ 0 ∧ (discrepancy v pr g (item v j)).totalDegree ≤ dim v p := by
  have fail := mt (cubes v (position g i)) bad
  push Not at fail
  obtain ⟨t,x,hx,bad⟩ := fail
  rw [rowAt_iff] at bad
  push Not at bad
  obtain ⟨w,hw,fail⟩ := bad
  obtain ⟨j,hj⟩ := indexed_row v hw
  refine ⟨j, ?_⟩
  rw [hj]
  constructor
  · obtain ⟨a,hr,hi⟩ := covers v t x hx i
    intro e
    have h := eval_discrepancy v pr g (vertex a) (.row t w)
    simp only [e, map_zero, Item.table, pointFor, targetFor, sub_zero, selector_vertex, ite_mul,
      one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, vertex_row v pr g _ t w hw, hr, hi] at h
    cases ebit : w.bit (column v (position g i) t x) (publicBit v t x) <;>
      simp_all
  · apply totalDegree_finsetSum_le
    intro b _
    exact (totalDegree_mul ..).trans (by simpa using total_selector_tau v (E := E) t b)

/-- The bad event is equality of the *native Boolean sum* and its PRODUCT target.
The stack, β and six earlier leaf claims are fixed before τ and α. -/
theorem rowConstraints_joint_bad_le [CharP E 2] [Fintype E] [DecidableEq E]
    (pr : Prior v E p) (g : Stack (2^p)) (i : Fin (2^p)) (bad : ¬ Reduction.Sets.Cubes (params v) (position g i)) :
    ((univ.filter (fun z : (Fin (dim v p) → E) × E =>
      (∑ b : Bits (dim v p), eval (vertex b) (row_table_poly v pr g z.1 z.2)) = target v pr z.2)).card : ℚ≥0) /
        (Fintype.card E : ℚ≥0)^(dim v p + 1) ≤ (dim v p + (batchDegree v) : ℕ) / (Fintype.card E : ℚ≥0) := by
  have hc := joint_coeff_bad_le (fun j => discrepancy v pr g (item v j))
    (false_coefficient v pr g i bad)
  simp only [sum_discrepancy, sub_eq_zero] at hc
  have hq : (0 : ℚ≥0) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  rw [div_le_div_iff₀ (pow_pos hq _) hq, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq.le


theorem form_degree (w : Form) (i : Fin (dim v p)) (u : ℕ ⊕ ℕ → Poly v E p)
    (hu : ∀ j, (u j).degreeOf i ≤ 1) : (w.value u).degreeOf i ≤ w.bound := by
  induction w with
  | affine b s =>
    by_cases h : s = ∅
    · subst s; cases b <;> simp [Form.value, Form.bound]
    · simp only [Form.value, Form.bound, h, ite_false]
      apply (degreeOf_add_le ..).trans
      exact max_le (by cases b <;> simp) (degree_sum _ _ _ _ (fun j _ => hu j))
  | plus a b ha hb => exact (degreeOf_add_le ..).trans (max_le_max ha hb)
  | times a b ha hb => exact (degreeOf_mul_le ..).trans (Nat.add_le_add ha hb)

theorem row_poly_degree_le (pr : Prior v E p) (g : Stack (2^p)) (τ : Fin (dim v p) → E)
    (α : E) (i : Fin (dim v p)) : (row_table_poly v pr g τ α).degreeOf i ≤ roundDegree := by
  have inp t k : (committed v pr g t k).degreeOf i ≤ 1 := degree_interpolate_one ..
  have form t w := form_degree v w i (fun k => committed v pr g t (.wire k)) (fun _ => inp _ _)
  apply degree_sum
  intro j _
  have hsel := degree_selector v (E := E) i (item v j).table (pointFor v pr τ (item v j))
  apply (degreeOf_mul_le ..).trans
  apply Nat.add_le_add (b := 1) (d := 3)
  · exact (degreeOf_C_mul_le ..).trans hsel
  · have hm : item v j ∈ items v := List.getElem_mem ..
    cases h : item v j with
    | row t w =>
      rw [h] at hm
      exact (form t w.form).trans ((quadratic v t w (row_entry v hm)).trans (by decide : 2 ≤ 3))
    | leaf t =>
      obtain ⟨hg,hp⟩ := port_bounds v t
      apply (degreeOf_add_le ..).trans (max_le (by simp) _)
      apply (degreeOf_mul_le ..).trans
      apply Nat.add_le_add (b := 2) (d := 1)
      · exact (degreeOf_mul_le ..).trans (Nat.add_le_add (inp t _) ((form t _).trans hg))
      · apply (degreeOf_add_le ..).trans (max_le _ _)
        · exact (degreeOf_add_le ..).trans (max_le (by simp) (inp t _))
        · apply degree_sum
          intro k _
          exact (degreeOf_C_mul_le ..).trans ((form t _).trans (hp _ (List.getElem_mem ..)))

end
end MldsaGkr.Proof.Protocol.Physical.Row
