import MldsaGkr.Extraction.Lift

namespace MldsaGkr.Extraction.Scheduled

open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

theorem legacy_lift {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 12) :
    WhirExt.liftErrorS (generated p) ≤ liftError := by
  unfold WhirExt.liftErrorS liftError
  gcongr
  exact_mod_cast (WhirExt.fixed_roundListSum_le lo hi).trans (by decide : 4936 ≤ 4938)

theorem legacy_exact (n : Count) (Q : ℕ) :
    innerErrorRom Q n.depth ≤ Extraction.innerErrorRom Q n.depth := by
  have lo := depth_ge n.val
  have hi := fixed_table_depth n.bounded
  have hr := skInner_roots (hi.trans (by decide)) (fixed_table_checked n)
  rw [skeleton_eq lo hi] at hr
  unfold innerErrorRom Extraction.innerErrorRom
  change Extraction.rootCount n.depth = rootCount n.depth at hr
  rw [← hr]
  dsimp only
  exact add_le_add (add_le_add le_rfl (add_le_add (legacy_lift lo hi) le_rfl)) le_rfl

end MldsaGkr.Extraction.Scheduled
