import MldsaGkr.Security128.SetsInner.Fees
import LeanVM.Protocol.KnowledgeSoundness

/-! Fix the parameter set, count and common image before the experiments.
The reductions from the compiled execution remain explicit hypotheses. -/
namespace MldsaGkr.Security128.SetsFinal

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Contraction.Sets
open MldsaGkr.Extraction.SetsBase.Scheduled MldsaGkr.Extraction.SetsFull.Scheduled
open MldsaGkr.Verifier (Digest)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir.Sound LeanVM.RpmVcv LeanVM.Guest.Batch OracleComp OracleSpec
open scoped ENNReal
set_option maxHeartbeats 2000000

variable (p : Params) (hp : Wide p)

abbrev PublicAdversary (n : ℕ) :=
  OracleComp Common.RandomPermutationOracles ((Fin n → Bridge.Sets.Record p) × Proof)

noncomputable def outerBad (im : Image) (D : ExactDecoder) (A : RandomPermutationAdversaryVcv) :=
  Pr{let z ← knowledgeSoundnessExperimentVcv A}[(∃ a, Sets.CommonStatement im a z.program z.input) ∧
    BreaksKnowledgeSoundnessVcv (Outer.transcriptExtractorAS D) z]

noncomputable def innerBad (D : ExactDecoder) (n : ℕ) (B : PublicAdversary p n) :=
  Pr{let z ← runAdversaryThen B fun a ↦
       Soundness.SetsRom.familyVerifier p hp n (dgOf p n a.1, a.2)}[
    z.1.2 = true ∧ ¬ PublicOut p n z.1.1.1
      (transcriptExtractIn p hp D (depth n) (dgOf p n z.1.1.1) z.2 z.1.1.2)]

theorem inner_off (D : ExactDecoder) {n : ℕ} (invalid : ¬ Verifier.Sets.validCount (variant p hp) n)
    (B : PublicAdversary p n) : innerBad p hp D n B = 0 := by
  let f : ((Fin n → Bridge.Sets.Record p) × Proof) → Digest × Proof := fun a ↦ (dgOf p n a.1, a.2)
  have reject := rpm_accept_off_guard p hp invalid (f <$> B)
  rw [runAdversaryThen_map, prEvent_map] at reject
  exact le_antisymm ((prEvent_mono _ _ _ (fun z h ↦ h.1)).trans reject.le) zero_le

noncomputable def innerBound (n X : ℕ) : ℝ≥0∞ :=
  if Verifier.Sets.validCount (variant p hp) n then min 1
    (SetsInner.innerRom p hp n X + rpmError (X + Soundness.SetsRom.QV p hp (depth n) * 4)) else 0

theorem inner_all (D : ExactDecoder) {n X : ℕ} {B : PublicAdversary p n}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost X) :
    innerBad p hp D n B ≤ innerBound p hp n X := by
  unfold innerBound
  split
  · exact le_min (prEvent_le_one _) (SetsInner.priced_innerExtractRpm_public p hp D n ‹_› hB)
  · exact (inner_off p hp D ‹_› B).le

/-- Separate whole logs, including failed trials, and independent decoder choices. -/
theorem three_games {n X : ℕ} (tag : Verifier.Sets.validCount (variant p hp) n) (cap : X ≤ 2^128)
    {im : Image} (image : CommonImage im) (Do Di : ExactDecoder)
    {A : RandomPermutationAdversaryVcv} {B : PublicAdversary p n} {C : BatchAdversary}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost X)
    (hB : Common.QueryCostAtMost B Common.permutationCallCost X)
    (hC : Common.QueryCostAtMost C Common.permutationCallCost X) :
    outerBad im Do A + innerBad p hp Di n B + spliceBad im.bytecode C ≤
      SetsInner.total p hp (depth n) X := by
  have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
  rw [← SetsInner.three_fees]
  exact add_le_add (add_le_add
    ((Sets.Outer.outer_rpm im Do hA).trans (SetsInner.outer_fee p hp ok cap))
    ((SetsInner.priced_innerExtractRpm_public p hp Di n tag hB).trans (SetsInner.inner_fee p hp tag cap)))
    ((Sets.splice_rpm image hC).trans (SetsInner.splice_fee p hp ok image cap))

noncomputable def bound (n X : ℕ) : ℝ≥0∞ :=
  if Verifier.Sets.validCount (variant p hp) n then min 1 (SetsInner.total p hp (depth n) X) else 0

/-- Conditional three-event estimate for one fixed count and one batching splice. -/
theorem combined (n X : ℕ) {im : Image} (image : CommonImage im)
    (Do Di : ExactDecoder) {A : RandomPermutationAdversaryVcv}
    {B : PublicAdversary p n} {C : BatchAdversary}
    (hA : Common.QueryCostAtMost A Common.permutationCallCost X)
    (hB : Common.QueryCostAtMost B Common.permutationCallCost X)
    (hC : Common.QueryCostAtMost C Common.permutationCallCost X)
    {P : ℝ≥0∞} (prob : P ≤ 1) (reject : ¬ Verifier.Sets.validCount (variant p hp) n → P = 0)
    (reduce : Verifier.Sets.validCount (variant p hp) n →
      P ≤ outerBad im Do A + innerBad p hp Di n B + spliceBad im.bytecode C) :
    P ≤ bound p hp n X := by
  unfold bound
  split
  · rename_i tag
    refine le_min prob ?_
    rcases le_or_gt X (2^128) with cap | large
    · exact (reduce tag).trans (three_games p hp tag cap image Do Di hA hB hC)
    · exact prob.trans (SetsInner.large_log p hp _ large)
  · exact (reject ‹_›).le

/-- The separate direct-leaf calculation. The written bridge uses native correspondence
and the classical split model. R is the deployed inner failure probability in Rec[n]. -/
theorem direct_leaf (n Q QK : ℕ) {α : Type} {g : Program} {vm : Machine α}
    {A : RandomPermutationAdversaryVcv} (hA : Common.QueryCostAtMost A Common.permutationCallCost Q)
    {P R : ℝ≥0∞} (reject : ¬ Verifier.Sets.validCount (variant p hp) n → P = 0)
    (lc : Verifier.Sets.validCount (variant p hp) n → LC g vm (.wide (variant p hp)) n)
    (bridge : Verifier.Sets.validCount (variant p hp) n → LC g vm (.wide (variant p hp)) n →
      P ≤ Pr{let z ← knowledgeSoundnessExperimentVcv A}[BreaksKnowledgeSoundnessVcv transcriptExtractor z] + R)
    (recursion : Verifier.Sets.validCount (variant p hp) n →
      R ≤ epsRomIn p hp n (Q + QK) + rpmError (Q + QK + Soundness.SetsRom.QV p hp (depth n) * 4)) :
    P ≤ Soundness.SetsFull.tagBound p hp n (knowledgeSoundnessBoundVcv Q +
      (epsRomIn p hp n (Q + QK) + rpmError (Q + QK + Soundness.SetsRom.QV p hp (depth n) * 4))) := by
  unfold Soundness.SetsFull.tagBound
  split
  · rename_i tag
    exact (bridge tag (lc tag)).trans (add_le_add (knowledgeSoundness_holds_vcv A Q hA) (recursion tag))
  · exact (reject ‹_›).le

end MldsaGkr.Security128.SetsFinal
