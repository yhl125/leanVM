import MldsaGkr.Soundness.Whir
import LeanVM.Protocol.Whir.Params.Slack

namespace MldsaGkr.WhirExt

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

variable {p : ℕ}

def roundListSumS (s : Schedule p) : ℕ :=
  ((List.range (witnessCodes s).length).map fun i ↦
    ((List.range (codes s i).ℓ).map fun j ↦ roundList (codes s i) j).sum).sum

def roundListsLeS (s : Schedule p) (c : ℕ) : Bool :=
  (List.range (witnessCodes s).length).all fun i ↦
    (List.range (codes s i).ℓ).all fun j ↦ decide (roundList (codes s i) j ≤ c)

def levelGapsS (s : Schedule p) : Bool :=
  (List.range (witnessCodes s).length).all fun i ↦
    decide ((codes s i).n * (codes s i).deg < (codes s i).thr 0 * (codes s i).thr 0)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem slack_counts (lo : 4 ≤ p) (hi : p ≤ 24) :
    levelGapsS (generated p) = true ∧ roundListsLeS (generated p) 296 = true := by
  interval_cases p <;> decide +kernel

theorem fixed_roundListSum_le (lo : 4 ≤ p) (hi : p ≤ 12) :
    roundListSumS (generated p) ≤ 4936 := by
  interval_cases p <;> decide +kernel

noncomputable def liftErrorS (s : Schedule p) : ℝ≥0∞ :=
  (roundListSumS s : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 135 + ((296 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128

theorem liftErrorS_le (lo : 4 ≤ p) (hi : p ≤ 24) :
    liftErrorS (generated p) ≤ 80 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by
  have cap : roundListSumS (generated p) ≤ 6074 := by
    interval_cases p <;> decide +kernel
  have h₁ : (roundListSumS (generated p) : ℝ≥0∞) * 2⁻¹ ^ 135 ≤ (2 : ℝ≥0∞)⁻¹ ^ 122 :=
    natMul_inv_pow_le ((Nat.mul_le_mul_right _ cap).trans (by norm_num))
  have h₂ : ((296 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 ≤ (2 : ℝ≥0∞)⁻¹ ^ 119 :=
    natMul_inv_pow_le (by norm_num)
  calc liftErrorS (generated p) ≤ (2 : ℝ≥0∞)⁻¹ ^ 122 + 2⁻¹ ^ 119 := add_le_add h₁ h₂
    _ = 72 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by
      rw [← Common.two_pow_mul_inv_pow 6 119, ← Common.two_pow_mul_inv_pow 3 122]
      ring
    _ ≤ 80 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by gcongr; norm_num

theorem card_tlist_round_leS {s : Schedule p} (hg : levelGapsS s = true) {i : ℕ}
    (hi : i < (witnessCodes s).length) (j : ℕ) {ρ : Type} [Fintype ρ]
    (Q : ρ → Fin (codes s i).n → E) :
    (tlist (codes s i).dom Q ((codes s i).thr j) (codes s i).deg).card ≤ roundList (codes s i) j := by
  simp only [levelGapsS, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hg
  have h := thr_zero_le (codes s i) j
  exact card_tlist_le_jl _ _ _ _ ((hg i hi).trans_le (Nat.mul_le_mul h h))

end MldsaGkr.WhirExt
