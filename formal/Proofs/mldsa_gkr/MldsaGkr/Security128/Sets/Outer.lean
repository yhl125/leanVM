import MldsaGkr.Security128.Sets.Outer.Family
import MldsaGkr.Security128.Sets.Outer.Targets
import MldsaGkr.Security128.Outer

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Sound LeanVM.Guest.Batch
open MldsaGkr.Contraction.Sets
open OracleComp OracleSpec
open scoped ENNReal

theorem verifier_cost :
    verifierQueries = 12770 ∧ verifierPermCalls = 12770 * 2^30 ∧
    verifierQueries * Sound.rootCap ≤ 2^64 ∧
    ∀ z, IsTotalQueryBound (verifierFam Sound.leanVmSeeds Sound.anyProgram z) verifierQueries :=
  ⟨rfl,rfl,(Nat.mul_le_mul_left verifierQueries rootCap_le).trans (by decide),
    fun z => by
      have v := Sound.isTotalQueryBound_leanVmFam z
      rw [leanVmQueryBound_eq] at v
      exact v⟩

theorem outer_target {X : ℕ} (small : X ≤ 2^128) :
    Security128.Outer.soundnessErrorAS X + rpmError (X + verifierPermCalls) ≤
      knowledgeSoundnessBoundVcv X := by
  refine le_trans ?_ (LeanVM.soundnessRpmAS_le_statement small)
  delta Security128.Outer.soundnessErrorAS LeanVM.soundnessErrorAS
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_right target.2.2.2.2.2 _) le_rfl) le_rfl) le_rfl) le_rfl

/-- One fixed image. Its statement may be selected on the adversary's actual log. -/
theorem outer_rom (im : Image) (D : ExactDecoder) {A : Adversary} {X : ℕ}
    (hA : A.IsTotalQueryBound X) :
    Pr{let z ← experiment A}[(∃ a, CommonStatement im a z.program z.input) ∧
      Breaks (Security128.Outer.extractorAS D) z] ≤ Security128.Outer.soundnessErrorAS X := by
  refine le_trans ?_ (Security128.Outer.knowledgeSoundnessRomAS D hA)
  exact prEvent_mono _ _ _ fun _ h => h.2

theorem outer_rpm (im : Image) (D : ExactDecoder) {A : RandomPermutationAdversaryVcv} {X : ℕ}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost X) :
    Pr{let z ← knowledgeSoundnessExperimentVcv A}[(∃ a, CommonStatement im a z.program z.input) ∧
      BreaksKnowledgeSoundnessVcv (Security128.Outer.transcriptExtractorAS D) z] ≤
      Security128.Outer.soundnessErrorAS X + rpmError (X + verifierPermCalls) := by
  refine le_trans ?_ (Security128.Outer.outer_rpm D hA)
  exact prEvent_mono _ _ _ fun _ h => h.2

/-- Each invocation has its own whole log bounded by X. Projecting the inner
records to their digest preserves that bound. Its extraction estimate is separate. -/
theorem three_logs {im : Image} (h : CommonImage im) (D : ExactDecoder) {X : ℕ}
    {α : Type} (digest : α → Digest256)
    {A : RandomPermutationAdversaryVcv} {B : OracleComp Common.RandomPermutationOracles (α × Proof)}
    {C : BatchAdversary}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost X)
    (hB : Common.QueryCostAtMost B Common.permutationCallCost X)
    (hC : Common.QueryCostAtMost C Common.permutationCallCost X) :
    let v := batchingQueryBound im.bytecode 17
    Pr{let z ← knowledgeSoundnessExperimentVcv A}[(∃ a, CommonStatement im a z.program z.input) ∧
      BreaksKnowledgeSoundnessVcv (Security128.Outer.transcriptExtractorAS D) z] ≤
        Security128.Outer.soundnessErrorAS X + rpmError (X + verifierPermCalls) ∧
    Common.QueryCostAtMost ((fun b => (digest b.1,b.2)) <$> B) Common.permutationCallCost X ∧
    spliceBad im.bytecode C ≤ ((X+v : ℕ) : ℝ≥0∞) * batchε 17 +
      (((X+v)*(X+v+1) : ℕ) : ℝ≥0∞) / 2^255 + rpmError (X+v*2^32) :=
  ⟨outer_rpm im D hA,Common.isWeightBound_map (fun b => (digest b.1,b.2)) hB,splice_rpm h hC⟩

end MldsaGkr.Security128.Sets.Outer
