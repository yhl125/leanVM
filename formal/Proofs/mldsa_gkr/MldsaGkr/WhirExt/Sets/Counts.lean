import MldsaGkr.WhirExt.Counts
import MldsaGkr.Soundness.SetsRom.Whir

namespace MldsaGkr.WhirExt.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (DepthOK)
open LeanVM.Protocol.Whir.Params
open scoped ENNReal

variable (p : Params) (hp : Wide p) {d : Nat}

theorem roundListSum_le (ok : DepthOK (variant p hp) d) :
    roundListSumS (Profiles.schedule (variant p hp) d) ≤ 2^19 := by
  obtain ⟨_,_,_,_,_,_,_,bound⟩ := Profiles.levels_ok (variant p hp) ok.1 (depth_le ok)
  exact bound.trans (by decide)

theorem fixed_roundListSum_le (lo : 4 ≤ d) (hi : d ≤ 12) :
    roundListSumS (Profiles.schedule (variant p hp) d) ≤ 2^19 :=
  roundListSum_le p hp ⟨lo,hi.trans (by cases variant p hp <;> decide)⟩

theorem liftErrorS_le (ok : DepthOK (variant p hp) d) :
    liftErrorS (Profiles.schedule (variant p hp) d) ≤ (2 : ℝ≥0∞)⁻¹ ^ 173 :=
  natMul_inv_pow_le ((Nat.mul_le_mul_right _ (roundListSum_le p hp ok)).trans (by norm_num))

end MldsaGkr.WhirExt.Sets
