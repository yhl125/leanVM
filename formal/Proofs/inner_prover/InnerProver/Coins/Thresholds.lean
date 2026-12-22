import InnerProver.Coins.Rpm

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open LeanVM
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

-- Tighten Compile/Rom/Complete.one_sub_pow_le_three_eighths.
-- Group the reference search into 128 blocks of 2^17 trials.
theorem tail_le : missProb 17 ^ (2^24) ≤ ENNReal.ofReal ((37/100 : ℝ)^128) := by
  have h : 0 ≤ 1 - (1/2 : ℝ)^17 := by norm_num
  have he : Real.exp (-1) ≤ 37/100 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) Real.exp_one_gt_d9.le
  have hb : (1 - (1/2 : ℝ)^17)^(2^17) ≤ 37/100 := by
    calc
      _ ≤ Real.exp (-((1/2 : ℝ)^17)) ^ (2^17) := by
        apply pow_le_pow_left₀ h
        rw [sub_eq_neg_add]
        exact Real.add_one_le_exp _
      _ = Real.exp (-1) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ _ := he
  rw [show 2^24 = 2^17 * 128 by decide, pow_mul, missProb_eq_ofReal, ← ENNReal.ofReal_pow h,
    ← ENNReal.ofReal_pow (pow_nonneg h _)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (pow_nonneg h _) hb _)

-- Use the larger shared error on both rows. The fuel proof actually saves its capacity term.
set_option exponentiation.threshold 600 in
theorem strict_thresholds {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24) :
    let gap := ((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 + rpmError (2^160)
    ((generated p).levels.length : ℝ≥0∞) * missProb 17 ^ (2^24) + gap < 1 / 2^179 ∧
    ((37*p + 114 : ℕ) : ℝ≥0∞) / 2^192 + gap < 1 / 2^115 := by
  intro gap
  have hg : gap = ENNReal.ofReal (((2^160 : ℝ)^2 / 2^576) + (2^160 : ℝ)^2 / 2^508) := by
    simp (disch := positivity) only [gap,rpmError,Nat.cast_pow,Nat.cast_ofNat,ENNReal.ofReal_add,
      ENNReal.ofReal_div_of_pos,ENNReal.ofReal_pow,ENNReal.ofReal_ofNat]
  have hl : ((generated p).levels.length : ℝ≥0∞) ≤ 9 := by
    exact_mod_cast (show (generated p).levels.length ≤ 9 by rw [levels_eq lo hi]; omega)
  have hc : ((37*p+114 : ℕ) : ℝ≥0∞) ≤ 1002 := by exact_mod_cast (show 37*p+114 ≤ 1002 by omega)
  rw [hg]
  constructor
  · refine lt_of_le_of_lt (add_le_add (mul_le_mul' hl tail_le) le_rfl) ?_
    rw [← ENNReal.ofReal_ofNat 9, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    norm_num
  · refine lt_of_le_of_lt (add_le_add (ENNReal.div_le_div_right hc _) le_rfl) ?_
    rw [← ENNReal.ofReal_ofNat 1002, ← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    norm_num

end MldsaGkr.Prover.Coins
