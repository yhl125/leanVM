import MldsaGkr.Reduction.TerminalDraw
import Mathlib.Algebra.Polynomial.Roots

namespace MldsaGkr.Reduction.Sumcheck
open Finset Polynomial
open MldsaGkr.Reduction.TerminalDraw (Bits weight)
noncomputable section
open scoped Classical

variable {F : Type*} [Field F]

/-- The full finite set of agreement points of two distinct polynomials. -/
def agreement (P Q : F[X]) : Finset F := (P-Q).roots.toFinset

theorem mem_agreement {P Q : F[X]} (h : P ≠ Q) (r : F) :
    r ∈ agreement P Q ↔ P.eval r = Q.eval r := by
  simp [agreement, mem_roots (sub_ne_zero.mpr h), eval_sub, sub_eq_zero]

theorem round_bad_le {P Q : F[X]} {d : ℕ} (_hne : P ≠ Q)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) : (agreement P Q).card ≤ d := by
  apply le_trans _ ((natDegree_sub_le P Q).trans (max_le hp hq))
  exact (Multiset.toFinset_card_le _).trans (card_roots' _)

theorem round_bad_on_le [DecidableEq F] (S : Finset F) {P Q : F[X]} {d : ℕ} (hne : P ≠ Q)
    (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d) :
    (S.filter (fun r => P.eval r = Q.eval r)).card ≤ d :=
  (card_le_card fun r hr => (mem_agreement hne r).mpr (mem_filter.mp hr).2).trans
    (round_bad_le hne hp hq)

open MvPolynomial
variable {v m n : ℕ}

/-- Interpolate a Boolean table on the indicated coordinates, in LSB-first order. -/
def interpolate (ix : Fin n → Fin v) (a : Bits n → F) : MvPolynomial (Fin v) F :=
  ∑ b, MvPolynomial.C (a b) * weight (fun i => MvPolynomial.X (ix i)) b

theorem eval_interpolate (ix : Fin n → Fin v) (a : Bits n → F) (r : Fin v → F) :
    MvPolynomial.eval r (interpolate ix a) = ∑ b, a b * weight (r ∘ ix) b := by
  simp [interpolate, weight, apply_ite (MvPolynomial.eval r)]

def vertex (b : Bits n) (i : Fin n) : F := if b i then 1 else 0

theorem weight_vertex (a b : Bits n) : weight (vertex a : Fin n → F) b =
    if b = a then 1 else 0 := by
  exact TerminalDraw.weight_at_vertex a b

theorem interpolate_at (ix : Fin n → Fin v) (a : Bits n → F) (b : Bits v) :
    MvPolynomial.eval (vertex b) (interpolate ix a) = a (b ∘ ix) := by
  rw [eval_interpolate]
  change (∑ c, a c * weight (vertex (b ∘ ix)) c) = _
  simp [weight_vertex, mul_ite]

theorem degree_interpolate (ix : Fin n → Fin v) (a : Bits n → F) :
    (interpolate ix a).totalDegree ≤ n := by
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_mul ..).trans
  simp only [totalDegree_C, zero_add]
  exact TerminalDraw.degree_weight ix b

/-- The univariate batch polynomial, coefficients in verifier order. -/
def powers (a : Fin (m+1) → F) : F[X] := ∑ j, Polynomial.monomial j.val (a j)

theorem powers_coeff (a : Fin (m+1) → F) (j : Fin (m+1)) : (powers a).coeff j = a j := by
  classical
  simp only [powers, finsetSum_coeff, Polynomial.coeff_monomial_apply, Fin.val_inj,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem powers_degree (a : Fin (m+1) → F) : (powers a).natDegree ≤ m := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_monomial_le ..).trans (by lia)

theorem powers_eval (a : Fin (m+1) → F) (x : F) :
    (powers a).eval x = ∑ j, a j * x^j.val := by simp [powers, Polynomial.eval_finsetSum]

theorem powers_roots [DecidableEq F] (S : Finset F) (a : Fin (m+1) → F) (h : ∃ j, a j ≠ 0) :
    (S.filter (fun x => (powers a).eval x = 0)).card ≤ m := by
  obtain ⟨j,h⟩ := h
  have ne : powers a ≠ 0 := fun e => h (by rw [← powers_coeff a j, e]; simp)
  simpa using round_bad_on_le S ne (powers_degree a) (Nat.zero_le m : (0 : F[X]).natDegree ≤ m)

variable [Fintype F] [DecidableEq F]

theorem zero_count_mul {A : MvPolynomial (Fin v) F} (hn : A ≠ 0) :
    (univ.filter (fun r => MvPolynomial.eval r A = 0)).card * Fintype.card F ≤
      A.totalDegree * Fintype.card F ^ v := by
  have hs := schwartz_zippel_totalDegree hn (univ : Finset F)
  simp only [card_univ, Fintype.piFinset_univ] at hs
  have hq : (0 : ℚ≥0) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  exact_mod_cast (div_le_div_iff₀ (pow_pos hq v) hq).mp hs

/-- Slice by τ. At an exceptional τ allow every α, and otherwise count the roots
of a polynomial whose distinguished coefficient is nonzero. -/
theorem joint_coeff_bad_le (a : Fin (m+1) → MvPolynomial (Fin v) F)
    (h : ∃ j, a j ≠ 0 ∧ (a j).totalDegree ≤ v) :
    (univ.filter (fun z : (Fin v → F) × F =>
      (powers (fun j => MvPolynomial.eval z.1 (a j))).eval z.2 = 0)).card ≤
        (v + m) * Fintype.card F ^ v := by
  classical
  obtain ⟨j, hn, hd⟩ := h
  let B := fun τ : Fin v → F => MvPolynomial.eval τ (a j) = 0
  let good := fun τ : Fin v → F => fun α : F =>
    (powers (fun k => MvPolynomial.eval τ (a k))).eval α = 0
  have hb := (zero_count_mul hn).trans (Nat.mul_le_mul_right _ hd)
  change (univ.filter B).card * _ ≤ _ at hb
  change (univ.filter (fun z : (Fin v → F) × F => good z.1 z.2)).card ≤ _
  calc
    _ = ∑ τ, (univ.filter (good τ)).card := by
      simp only [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
    _ ≤ ∑ τ, ((if B τ then Fintype.card F else 0) + m) := by
      apply sum_le_sum
      intro τ _
      by_cases e : B τ
      · simp only [e, ite_true]
        exact (card_filter_le ..).trans (by simp)
      · simp only [e, ite_false, zero_add]
        exact powers_roots univ (fun k => MvPolynomial.eval τ (a k)) ⟨j,e⟩
    _ = (univ.filter B).card * Fintype.card F + Fintype.card F ^ v * m := by
      simp [sum_add_distrib]
      rw [← sum_filter (s := univ) (p := B) (f := fun _ => Fintype.card F)]
      simp
    _ ≤ _ := by rw [Nat.add_mul, Nat.mul_comm m]; lia

end
end MldsaGkr.Reduction.Sumcheck
