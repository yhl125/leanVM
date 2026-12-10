import MldsaGkr.Extraction.Scheduled.Cut

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Protocol.EndToEnd.Sound

theorem front_eq {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 12) : skFront p = Extraction.skFront p := by
  simp only [skFront, Extraction.skFront, skCommitStack,
      config_matches_stock_ladder lo hi, WhirExt.skCommitStackS]
  cases config (generated p) <;> rfl

theorem skeleton_eq {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 12) : skInner p = Extraction.skInner p := by
  simp only [skInner, Extraction.skInner, front_eq lo hi, skWhir,
      config_matches_stock_ladder lo hi, WhirExt.skWhirS]

end MldsaGkr.Extraction.Scheduled
