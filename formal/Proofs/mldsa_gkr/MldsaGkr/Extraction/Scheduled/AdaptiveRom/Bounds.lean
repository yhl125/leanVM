import MldsaGkr.Extraction.Scheduled.AdaptiveRom.Program

namespace MldsaGkr.Extraction.Scheduled.Adaptive
open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile OracleComp
open scoped ENNReal

theorem depth_top : depth (2 ^ 24) = 24 := by decide +kernel

theorem checked_top : Checked 24 (generated 24) := by
  rw [← depth_top]
  exact (profile _ (by decide) ((tag_iff_count _).mpr le_rfl)).property

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Use the largest verifier and number of roots, with a separate uniform lift allowance. -/
theorem maxima {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24) :
    QV (generated p) ≤ QV (generated 24) ∧ rootCount p ≤ rootCount 24 := by
  constructor
  · by_cases he : p = 24
    · exact le_of_eq (congrArg (fun i => QV (generated i)) he)
    have top : QV (generated 24) = 33577421 := by decide +kernel
    have cap := (WhirExt.QV_add_le_B lo hi).trans
      (Nat.pow_le_pow_right (by decide) (show max 15 (p+2) ≤ 25 by omega))
    omega
  · unfold rootCount
    rw [WhirExt.levels_count lo hi,WhirExt.levels_count (by decide) le_rfl]
    omega

noncomputable def verifier (a : Output) :=
  familyVerifier (count a.1) (scheduleFor (count a.1)) a.2

theorem cost (a : Output) : IsTotalQueryBound (verifier a) (QV (generated 24)) := by
  rw [verifier, schedule]
  exact (queryBound _ _ (checked a.1) _).mono (maxima (depth_ge _) (cap a.1)).1

end MldsaGkr.Extraction.Scheduled.Adaptive
