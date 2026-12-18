import MldsaGkr.Soundness.Whir
import LeanVM.Protocol.Whir.Params.Slack

namespace MldsaGkr.WhirExt

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

variable {p : ℕ}

def roundListSumS (s : Schedule p) : ℕ :=
  ((List.range (witnessCodes s).length).map fun i ↦
    (codes s i).ℓ * (codes s i).listMax).sum

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem roundListSum_le (lo : 4 ≤ p) (hi : p ≤ 24) :
    roundListSumS (generated p) ≤ 2^19 := by
  interval_cases p <;> decide +kernel

theorem fixed_roundListSum_le (lo : 4 ≤ p) (hi : p ≤ 12) :
    roundListSumS (generated p) ≤ 2^19 := roundListSum_le lo (by omega)

noncomputable def liftErrorS (s : Schedule p) : ℝ≥0∞ :=
  (roundListSumS s : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 192

theorem liftErrorS_le (lo : 4 ≤ p) (hi : p ≤ 24) :
    liftErrorS (generated p) ≤ (2 : ℝ≥0∞)⁻¹ ^ 173 :=
  natMul_inv_pow_le ((Nat.mul_le_mul_right _ (roundListSum_le lo hi)).trans (by norm_num))

theorem card_tlist_round_leS {s : Schedule p} (hs : Checked p s) {i : ℕ}
    (hi : 1 ≤ (codes s i).ℓ) {ρ : Type} [Fintype ρ] (Q : ρ → Fin (codes s i).n → E) :
    (tlist (codes s i).dom Q (codes s i).A (codes s i).deg).card ≤ (codes s i).listMax :=
  card_tlist_le_jl _ _ _ _ ((roundBounds hs i).gap hi)

end MldsaGkr.WhirExt
