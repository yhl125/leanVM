import MldsaGkr.Reduction.RowConstraints.Polynomial

namespace MldsaGkr.Reduction.RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.Records
open MldsaGkr.Reduction.TerminalDraw (Bits)
open MldsaGkr.Reduction.Sumcheck
open Finset MvPolynomial
noncomputable section
open scoped Classical
set_option maxRecDepth 65536

variable {E : Type*} [Field E] {p : ℕ}

theorem Form.degree (w : Form) (i : Fin (dim p)) (u : ℕ ⊕ ℕ → Poly E p)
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

def roundDegree := 1 + max 2 (1 + 1 + 1)

theorem row_poly_degree_le (pr : Prior E p) (g : Stack (2^p)) (τ : Fin (dim p) → E)
    (α : E) (i : Fin (dim p)) : (row_table_poly pr g τ α).degreeOf i ≤ roundDegree := by
  have inp t k : (committed pr g t k).degreeOf i ≤ 1 := degree_interpolate_one ..
  have form t w := Form.degree w i (fun k => committed pr g t (.wire k)) (fun _ => inp _ _)
  apply degree_sum
  intro j _
  have hsel := degree_selector (E := E) i (item j).table (pointFor pr τ (item j))
  apply (degreeOf_mul_le ..).trans
  apply Nat.add_le_add (b := 1) (d := 3)
  · exact (degreeOf_C_mul_le ..).trans hsel
  · have hm : item j ∈ items := List.getElem_mem ..
    cases h : item j with
    | row t w =>
      rw [h] at hm
      exact (form t w.form).trans ((quadratic t w (row_entry hm)).trans (by decide : 2 ≤ 3))
    | leaf t =>
      obtain ⟨hg,hp⟩ := port_bounds t
      apply (degreeOf_add_le ..).trans (max_le (by simp) _)
      apply (degreeOf_mul_le ..).trans
      apply Nat.add_le_add (b := 2) (d := 1)
      · exact (degreeOf_mul_le ..).trans (Nat.add_le_add (inp t _) ((form t _).trans hg))
      · apply (degreeOf_add_le ..).trans (max_le _ _)
        · exact (degreeOf_add_le ..).trans (max_le (by simp) (inp t _))
        · apply degree_sum
          intro k _
          exact (degreeOf_C_mul_le ..).trans ((form t _).trans (hp _ (List.getElem_mem ..)))

/-- Freeze every variable except i, retaining its actual exponent in each monomial. -/
def linePoly {v : ℕ} (A : MvPolynomial (Fin v) E) (i : Fin v) (x : Fin v → E) : Polynomial E :=
  ∑ m ∈ A.support, Polynomial.monomial (m i) (A.coeff m * ∏ j ∈ univ.erase i, x j ^ m j)

theorem line_degree {v} (A : MvPolynomial (Fin v) E) (i : Fin v) (x : Fin v → E) :
    (linePoly A i x).natDegree ≤ A.degreeOf i :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ h =>
    (Polynomial.natDegree_monomial_le ..).trans (monomial_le_degreeOf i h)

theorem line_eval {v} (A : MvPolynomial (Fin v) E) (i : Fin v) (x : Fin v → E) (s : E) :
    (linePoly A i x).eval s = eval (Function.update x i s) A := by
  rw [eval_eq']
  simp only [linePoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  apply sum_congr rfl
  intro m _
  rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self, mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

def roundBase {v : ℕ} (i : Fin v) (pre : Fin i.val → E) (b : Bits (v-(i.val+1))) (j : Fin v) : E :=
  if h : j.val < i.val then pre ⟨_,h⟩ else
  if h : i.val < j.val then vertex b ⟨j.val-(i.val+1), by have := j.isLt; lia⟩ else 0

def honestRound {v} (A : MvPolynomial (Fin v) E) (i : Fin v) (pre : Fin i.val → E) :=
  ∑ b : Bits (v-(i.val+1)), linePoly A i (roundBase i pre b)

theorem honest_round_eval {v} (A : MvPolynomial (Fin v) E) (i : Fin v) (pre : Fin i.val → E) (r : E) :
    (honestRound A i pre).eval r = ∑ b : Bits (v-(i.val+1)),
      eval (Function.update (roundBase i pre b) i r) A := by
  simp [honestRound, Polynomial.eval_finsetSum, line_eval]

theorem honest_round_bad_le [Fintype E] [DecidableEq E] {v d : ℕ}
    {A : MvPolynomial (Fin v) E} {i : Fin v} {pre : Fin i.val → E} {P : Polynomial E} {c : E}
    (wrong : let Q := honestRound A i pre; c ≠ Q.eval 0 + Q.eval 1)
    (pass : P.eval 0 + P.eval 1 = c) (hp : P.natDegree ≤ d) (bound : A.degreeOf i ≤ d) :
    (univ.filter (fun r => P.eval r = (honestRound A i pre).eval r)).card ≤ d :=
  round_bad_on_le univ (fun e => wrong (e ▸ pass.symm)) hp
    (Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ => (line_degree ..).trans bound)

/-- Four transmitted scalars determine all five coefficients. -/
def received [CharP E 2] (c c₀ c₂ c₃ c₄ : E) : Polynomial E :=
  powers ![c₀, c+c₂+c₃+c₄, c₂, c₃, c₄]

theorem received_endpoints [CharP E 2] (c a b d e : E) :
    (received c a b d e).eval 0 + (received c a b d e).eval 1 = c := by
  simp [received, powers_eval, Fin.sum_univ_succ, add_left_comm, add_comm,
    CharTwo.add_self_eq_zero]

theorem rowConstraints_round_bad_le [CharP E 2] [Fintype E] [DecidableEq E] (pr : Prior E p)
    (g : Stack (2^p)) (τ : Fin (dim p) → E) (α : E) (i : Fin (dim p)) (pre : Fin i.val → E)
    (c c₀ c₂ c₃ c₄ : E)
    (wrong : let Q := honestRound (row_table_poly pr g τ α) i pre; c ≠ Q.eval 0 + Q.eval 1) :
    (univ.filter (fun r => (received c c₀ c₂ c₃ c₄).eval r =
      (honestRound (row_table_poly pr g τ α) i pre).eval r)).card ≤ roundDegree := by
  exact honest_round_bad_le wrong (received_endpoints ..) (powers_degree _)
    (row_poly_degree_le pr g τ α i)

end
end MldsaGkr.Reduction.RowConstraints
