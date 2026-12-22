import InnerProver.Rpm.Bounds

namespace MldsaGkr.Prover
open Root LeanVM.Protocol.Compile.Rom
open scoped ENNReal

def Q : Nat := 2 ^ 160
def gap : Rat := (Q : Rat)^2 / 2^576 + (Q : Rat)^2 / 2^508
def fuelTerm (p : Nat) : Rat :=
  ((generated p).levels.length : Rat) * (1 - 1 / (2 : Rat)^17) ^ referenceFuel
def coordTerm (p : Nat) : Rat := ((37 * p + 114 : Nat) : Rat) / 2^192

abbrev Game := Rpm.Comp (Attempt × Bool)
def guarantee (p : Nat) (X : Game) : Prop :=
  let prob := Rpm.Pr (Rpm.run X)
  X.QueryCostAtMost Rpm.permutationCallCost Q ∧
  prob (fun z => z.1 = .error .fuel) ≤ fuelTerm p + gap ∧
  fuelTerm p + gap < 1 / (2 : Rat)^179 ∧
  prob (fun z => z.1 = .error .coordinate) ≤ coordTerm p + gap ∧
  coordTerm p + gap < 1 / (2 : Rat)^115 ∧
  prob (fun z => z.2 = false ∧ z.1 ≠ .error .fuel ∧ z.1 ≠ .error .coordinate) = 0 ∧
  prob (fun z => z.2 = false) ≤ fuelTerm p + coordTerm p + gap

private theorem fuel_nonneg (p : Nat) : 0 ≤ fuelTerm p :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

private theorem cast_fuel (p : Nat) :
    ENNReal.ofReal (fuelTerm p : ℝ) =
      ((generated p).levels.length : ℝ≥0∞) * missProb 17 ^ (2^24) := by
  rw [fuelTerm,Rat.cast_mul,ENNReal.ofReal_mul (by positivity),
    Rpm.ofReal_ratCast_natCast,Rpm.ofReal_ratCast_pow _ (by norm_num),missProb_eq_ofReal]
  rw [Rat.cast_sub,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,div_pow,one_pow]
  rfl

private theorem cast_coord (p : Nat) :
    ENNReal.ofReal (coordTerm p : ℝ) = ((37*p + 114 : ℕ) : ℝ≥0∞) / 2^192 := by
  rw [coordTerm,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,
    ENNReal.ofReal_div_of_pos (by positivity),Rpm.ofReal_ratCast_natCast,
    ENNReal.ofReal_pow zero_le_two,ENNReal.ofReal_ofNat]

private theorem cast_gap :
    ENNReal.ofReal (gap : ℝ) = ((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 + LeanVM.rpmError (2^160) := by
  simp (disch := positivity) only [gap, Q, LeanVM.rpmError, Rat.cast_add, Rat.cast_div,
    Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,ENNReal.ofReal_add,ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_pow,ENNReal.ofReal_ofNat,ENNReal.ofReal_natCast]

private theorem rat_le {x y : Rat} (hy : 0 ≤ y)
    (h : ENNReal.ofReal (x : ℝ) ≤ ENNReal.ofReal (y : ℝ)) : x ≤ y :=
  Rat.cast_le.mp ((ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr hy)).mp h)

private theorem strict {x : Rat} {k : Nat}
    (h : ENNReal.ofReal (x : ℝ) < 1 / 2^k) : x < 1 / (2 : Rat)^k := by
  apply (Rat.cast_lt (K := ℝ)).mp
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
  apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp
  rwa [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_one]

theorem complete_A (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (D : D32) (g : WordStack n) (hg : Good n D g) :
    guarantee (depth n) (trial Rpm.queryPermutation n D
      (attempt Rpm.queryPermutation n D g referenceFuel)) := by
  obtain ⟨cost, fuel, coord, residual, joint⟩ := RpmProof.trial_bounds n lo hi D g hg
  obtain ⟨hf,hc⟩ := Coins.strict_thresholds (depth_ge n) ((depth_le_iff n 24).mpr ⟨by decide,hi⟩)
  have hg₀ : 0 ≤ gap := by unfold gap; positivity
  have hc₀ : 0 ≤ coordTerm (depth n) := by unfold coordTerm; positivity
  have hf₀ := fuel_nonneg (depth n)
  refine ⟨?_,rat_le (add_nonneg hf₀ hg₀) ?_, strict ?_, rat_le (add_nonneg hc₀ hg₀) ?_,
    strict ?_, le_antisymm (rat_le le_rfl ?_) (Rpm.Pr_nonneg _ _),
    rat_le (add_nonneg (add_nonneg hf₀ hc₀) hg₀) ?_⟩
  · rw [Rpm.queryCostAtMost_permutationCallCost_iff] at cost ⊢
    exact cost.mono (by decide)
  · rw [Rpm.ofReal_ratCast_add hf₀ hg₀,cast_fuel,cast_gap]
    exact fuel
  · rw [Rpm.ofReal_ratCast_add hf₀ hg₀,cast_fuel,cast_gap]
    exact hf
  · rw [Rpm.ofReal_ratCast_add hc₀ hg₀,cast_coord,cast_gap]
    exact coord
  · rw [Rpm.ofReal_ratCast_add hc₀ hg₀,cast_coord,cast_gap]
    exact hc
  · exact residual.le.trans bot_le
  · rw [Rpm.ofReal_ratCast_add (add_nonneg hf₀ hc₀) hg₀,
      Rpm.ofReal_ratCast_add hf₀ hc₀,cast_fuel,cast_coord,cast_gap]
    exact joint

theorem complete_A_batch (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (b : Batch n) (hb : Hstack n b) :
    guarantee (depth n) (trial Rpm.queryPermutation n (statement b)
      (batchAttempt Rpm.queryPermutation n b referenceFuel)) := by
  obtain ⟨g,hg,good⟩ := hb
  rw [batchAttempt,hg]
  exact complete_A n lo hi (statement b) g good

end MldsaGkr.Prover
