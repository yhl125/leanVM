module

public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.NNRat

public section

namespace MldsaGkr.Reduction.TerminalDraw

open Finset MvPolynomial
noncomputable section

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Bit zero is the low bit of the native table index. -/
def address (n : ℕ) : Bits n ≃ Fin (2^n) :=
  (Equiv.piCongrRight (fun _ => finTwoEquiv.symm)).trans finFunctionFinEquiv

theorem address_val {n} (b : Bits n) :
    (address n b).val = ∑ i, if b i then 2 ^ i.val else 0 := by
  change (finFunctionFinEquiv (fun i => finTwoEquiv.symm (b i))).val = _
  rw [finFunctionFinEquiv_apply]
  apply sum_congr rfl
  intro i _
  cases b i <;> simp [finTwoEquiv]

def weight {R : Type*} [CommRing R] {n} (r : Fin n → R) (b : Bits n) : R :=
  ∏ i, if b i then r i else 1 - r i

/-- Native initial.mu is the 16-entry low-lane table; initial.point retains the high bits. -/
theorem lane_pack_weight {R : Type*} [CommRing R] {h} (r : Fin (4+h) → R)
    (b : Bits (4+h)) :
    weight r b = weight (fun i => r (i.castAdd h)) (fun i => b (i.castAdd h)) *
      weight (fun j => r (j.natAdd 4)) (fun j => b (j.natAdd 4)) := by
  exact Fin.prod_univ_add _

private theorem sum_weight {R : Type*} [CommRing R] {n} (r : Fin n → R) :
    ∑ b, weight r b = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then r i else 1 - r i)]
  simp

theorem weight_at_vertex {R : Type*} [CommRing R] {n} (a b : Bits n) :
    weight (fun i => if a i then (1 : R) else 0) b = if b = a then 1 else 0 := by
  classical
  have h (i : Fin n) : (if b i then (if a i then (1 : R) else 0)
      else 1 - (if a i then 1 else 0)) = if b i = a i then 1 else 0 := by
    cases a i <;> cases b i <;> simp
  simp only [weight, h, Fintype.prod_boole, ← funext_iff]

variable {E : Type*} [Field E] {k t : ℕ}

abbrev Table (E : Type*) (k t : ℕ) := Bits k → Bits t → E

/-- Every row, including a dummy batch position, has the same public target. -/
def prescribed (T : ℕ) : Table E k t :=
  fun _ c => if (address t c).val < T then 1 else 0

/-- Tensor-product interpolation, with instance bits followed by terminal bits. -/
def mle (a : Table E k t) : MvPolynomial (Fin (k + t)) E :=
  ∑ c, ∑ b, C (a b c) * weight (fun i => X (i.castAdd t)) b *
    weight (fun j => X (j.natAdd k)) c

private theorem eval_weight {d n} (r : Fin d → E) (f : Fin n → Fin d) (b : Bits n) :
    eval r (weight (fun i => X (f i)) b) = weight (fun i => r (f i)) b := by
  simp [weight, apply_ite (eval r)]

theorem eval_mle (a : Table E k t) (r : Fin (k+t) → E) :
    eval r (mle a) = ∑ c, ∑ b, a b c * weight (fun i => r (i.castAdd t)) b *
      weight (fun j => r (j.natAdd k)) c := by
  simp [mle, eval_weight]

def publicValue (T : ℕ) (r : Fin (k+t) → E) : E :=
  ∑ j ∈ univ.filter (fun j : Fin (2^t) => j.val < T),
    weight (fun i => r (i.natAdd k)) ((address t).symm j)

theorem prescribed_terminal_eval (T : ℕ) (r : Fin (k+t) → E) :
    eval r (mle (prescribed T : Table E k t)) = publicValue T r := by
  rw [eval_mle, publicValue, sum_filter, ← (address t).sum_comp]
  apply sum_congr rfl
  intro c _
  by_cases h : (address t c).val < T <;> simp [prescribed, h, ← sum_mul, sum_weight]

theorem eval_vertex (a : Table E k t) (b : Bits k) (c : Bits t) :
    eval (Fin.append (fun i => if b i then 1 else 0) (fun j => if c j then 1 else 0))
      (mle a) = a b c := by
  classical
  simp [eval_mle, Fin.append_left, Fin.append_right, weight_at_vertex, mul_ite]

theorem mle_ne_of_diff (a z : Table E k t) (h : ∃ b c, a b c ≠ z b c) : mle a ≠ mle z := by
  obtain ⟨b, c, h⟩ := h
  intro he
  apply h
  rw [← eval_vertex a b c, he, eval_vertex]

theorem degree_weight {d n} (f : Fin n → Fin d) (b : Bits n) :
    (weight (fun i => X (R := E) (f i)) b).totalDegree ≤ n := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      apply sum_le_sum
      intro i _
      cases b i
      · simpa using totalDegree_sub (1 : MvPolynomial (Fin d) E) (X (f i))
      · simp
    _ = n := by simp

theorem degree_mle (a : Table E k t) : (mle a).totalDegree ≤ k + t := by
  apply totalDegree_finsetSum_le
  intro c _
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_mul ..).trans
  apply Nat.add_le_add _ (degree_weight _ _)
  apply (totalDegree_mul ..).trans
  simpa using degree_weight (E := E) (fun i : Fin k => i.castAdd t) b

/-- Uniform joint point, conditional on a table fixed before sampling. -/
theorem bad_terminal_draws_le [Fintype E] [DecidableEq E] (T : ℕ) (a : Table E k t)
    (bad : ∃ b c, a b c ≠ prescribed T b c) :
    ((univ.filter (fun r : Fin (k+t) → E => eval r (mle a) = publicValue T r)).card : ℚ≥0) /
      (Fintype.card E : ℚ≥0) ^ (k+t) ≤ (k+t : ℕ) / (Fintype.card E : ℚ≥0) := by
  classical
  let q := mle a - mle (prescribed T : Table E k t)
  have hn : q ≠ 0 := sub_ne_zero.mpr (mle_ne_of_diff _ _ bad)
  have hd : q.totalDegree ≤ k+t :=
    (totalDegree_sub ..).trans (max_le (degree_mle _) (degree_mle _))
  have hs := schwartz_zippel_totalDegree hn (univ : Finset E)
  simp [q, sub_eq_zero, prescribed_terminal_eval] at hs
  apply hs.trans
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)

inductive Family | eightButterflies | fourButterflies | oneButterfly | pw

def Family.live : Family → ℕ | .pw => 51 | _ => 74

def Family.instanceBits (p : ℕ) : Family → ℕ
  | .eightButterflies => p+13 | .fourButterflies => p+12 | .oneButterfly | .pw => p+10

abbrev Family.startBits (f : Family) (p : ℕ) := f.instanceBits p + Nat.clog 2 f.live

theorem family_bad_terminal_draws_le [Fintype E] [DecidableEq E] (f : Family) (p : ℕ)
    (a : Table E (f.instanceBits p) (Nat.clog 2 f.live))
    (bad : ∃ b c, a b c ≠ prescribed f.live b c) :
    ((univ.filter (fun r : Fin (f.startBits p) → E =>
      eval r (mle a) = publicValue (k := f.instanceBits p) (t := Nat.clog 2 f.live) f.live r)).card : ℚ≥0) /
      (Fintype.card E : ℚ≥0) ^ f.startBits p ≤ f.startBits p / (Fintype.card E : ℚ≥0) :=
  bad_terminal_draws_le f.live a bad

end
end MldsaGkr.Reduction.TerminalDraw
