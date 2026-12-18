import MldsaGkr.Security128.Fees

/-! One fixed tag and one invocation of each experiment. The reduction from a
    compiled execution to these events is an explicit premise. -/
namespace MldsaGkr.Security128

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir.Sound LeanVM.RpmVcv LeanVM.Guest.Batch OracleComp OracleSpec
open MldsaGkr.Bridge.StatementTree (Record)
open MldsaGkr.Extraction.Scheduled MldsaGkr.Verifier
open scoped ENNReal
set_option maxHeartbeats 2000000

abbrev PublicAdversary (n : ℕ) :=
  OracleComp Common.RandomPermutationOracles ((Fin n → Record) × Proof)

noncomputable def outerBad (D : ExactDecoder) (A : RandomPermutationAdversaryVcv) :=
  Pr{let z ← knowledgeSoundnessExperimentVcv A}[
    BreaksKnowledgeSoundnessVcv (Outer.transcriptExtractorAS D) z]

noncomputable def innerBad (D : ExactDecoder) (n : ℕ) (B : PublicAdversary n) :=
  Pr{let z ← runAdversaryThen B fun a ↦
       MldsaGkr.familyVerifier n (scheduleFor n) (dgOf n a.1, a.2)}[
    z.1.2 = true ∧ ¬ PublicOut n z.1.1.1
      (transcriptExtractIn D (depth n) (dgOf n z.1.1.1) z.2 z.1.1.2)]

theorem inner_off (D : ExactDecoder) {n : ℕ} (invalid : ¬validCount n) (B : PublicAdversary n) :
    innerBad D n B = 0 := by
  let f : ((Fin n → Record) × Proof) → Digest × Proof := fun a ↦ (dgOf n a.1, a.2)
  have reject := rpm_accept_off_guard invalid (f <$> B)
  rw [runAdversaryThen_map, prEvent_map] at reject
  exact le_antisymm ((prEvent_mono _ _ _ (fun z h ↦ h.1)).trans reject.le) zero_le

noncomputable def innerBound (n X : ℕ) : ℝ≥0∞ :=
  if validCount n then min 1
    (innerRom n X + rpmError (X + QV (generated (depth n)) * 4)) else 0

theorem inner_all (D : ExactDecoder) {n X : ℕ} {B : PublicAdversary n}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost X) :
    innerBad D n B ≤ innerBound n X := by
  unfold innerBound
  split
  · exact le_min (prEvent_le_one _) (priced_innerExtractRpm_public D n ‹_› hB)
  · exact (inner_off D ‹_› B).le

/-- Before taking the minimum with one. The two decoders can be chosen independently. -/
theorem three_games {n X : ℕ} (tag : validCount n) (cap : X ≤ 2^128)
    {image : List K} (pad : image.length = 2 ^ Nat.log2 image.length)
    (dim : Nat.log2 image.length ≤ 34) (Do Di : ExactDecoder)
    {A : RandomPermutationAdversaryVcv} {B : PublicAdversary n} {C : BatchAdversary}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost X)
    (hB : Common.QueryCostAtMost B Common.permutationCallCost X)
    (hC : Common.QueryCostAtMost C Common.permutationCallCost X) :
    outerBad Do A + innerBad Di n B + spliceBad image C ≤ total (depth n) X := by
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; omega
  rw [← three_fees]
  exact add_le_add (add_le_add
    ((Outer.outer_rpm Do hA).trans (outer_fee lo hi cap))
    ((priced_innerExtractRpm_public Di n tag hB).trans (inner_fee tag cap)))
    ((splice_rpm pad hC).trans (splice_fee lo hi dim cap))

noncomputable def bound (n X : ℕ) : ℝ≥0∞ :=
  if validCount n then min 1 (total (depth n) X) else 0

/-- P denotes the probability assigned to this fixed-count reduction.
    Invalid counts must reject. Costs bound each whole log, including failed paths. -/
theorem combined (n X : ℕ) {image : List K}
    (pad : image.length = 2 ^ Nat.log2 image.length) (dim : Nat.log2 image.length ≤ 34)
    (Do Di : ExactDecoder) {A : RandomPermutationAdversaryVcv}
    {B : PublicAdversary n} {C : BatchAdversary}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost X)
    (hB : Common.QueryCostAtMost B Common.permutationCallCost X)
    (hC : Common.QueryCostAtMost C Common.permutationCallCost X)
    {P : ℝ≥0∞} (prob : P ≤ 1) (reject : ¬validCount n → P = 0)
    (reduce : validCount n → P ≤ outerBad Do A + innerBad Di n B + spliceBad image C) :
    P ≤ bound n X := by
  unfold bound
  split
  · rename_i tag
    refine le_min prob ?_
    rcases le_or_gt X (2^128) with cap | large
    · exact (reduce tag).trans (three_games tag cap pad dim Do Di hA hB hC)
    · exact prob.trans (large_log _ large)
  · exact (reject ‹_›).le

end MldsaGkr.Security128
