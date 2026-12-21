import MldsaGkr.Security128.SetsFinal.Combined
import MldsaGkr.Extraction.SetsFull.Scheduled.Compatibility
import MldsaGkr.Soundness.SetsFull.FixedTableEveryN

/-! Transport the scheduled prices to the fixed programs on Count only. -/
namespace MldsaGkr.Security128.SetsFinal.Fixed

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Bridge.StatementTree (Count)
open MldsaGkr.Extraction (romStepC experiment_cache detRunT rpmRunT_le_det)
open MldsaGkr.Extraction.SetsFull.Scheduled
open MldsaGkr.Verifier (Digest)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir.Sound LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal
set_option maxHeartbeats 2000000

variable (p : Params) (hp : Wide p)

theorem full_log (n : Count) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    ∀ G ∈ Soundness.SetsFull.fixedGoals p hp n,
      Soundness.SetsRom.PrFullLog A (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)
        (Soundness.SetsFull.deployedEvent p hp n.val n.depth G) ≤
        logFee (Q + Soundness.SetsRom.QV p hp n.depth) (price (SetsInner.subtotal p hp n.depth)) := by
  rw [Soundness.SetsFull.goals_eq, ← Soundness.SetsFull.reference_family]
  intro G mem
  rw [← Soundness.SetsFull.reference_event]
  exact SetsInner.full_log p hp (legacy_tag p hp n) A Q hA G mem

theorem rom (D : ExactDecoder) (n : Count) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[
      Extraction.SetsBase.BreaksIn p hp D n z] ≤ SetsInner.innerRom p hp n.val Q := by
  rw [experiment_cache, prEvent_map]
  have h := SetsInner.priced_innerExtract_logged2 p hp D n.val (legacy_tag p hp n) A Q hA
  rw [legacy_family p hp] at h
  simp only [legacy_good p n, legacy_extractor p hp (depth_ge n.val) (fixed_table_depth n.bounded)] at h
  exact h

theorem rpm_det (D : ExactDecoder) (n : Count)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[
      Extraction.SetsBase.BreaksInT p hp D n z] ≤
      SetsInner.innerRom p hp n.val Q + rpmError (Q + Soundness.SetsRom.QV p hp n.depth * 4) := by
  have h := SetsInner.priced_innerExtractRpm_det p hp D n.val (legacy_tag p hp n) A hA
  rw [legacy_family p hp] at h
  have same : Extraction.SetsBase.Scheduled.BreaksInT p hp D n.val =
      Extraction.SetsBase.BreaksInT p hp D n := by
    funext z
    simp only [Extraction.SetsBase.Scheduled.BreaksInT, Extraction.SetsBase.BreaksInT,
      legacy_good p n, legacy_transcript p hp D n]
  rw [same] at h
  exact h

theorem rpm (D : ExactDecoder) (n : Count)
    {B : OracleComp Common.RandomPermutationOracles (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[
      Extraction.SetsBase.BreaksInT p hp D n z] ≤
      SetsInner.innerRom p hp n.val Q + rpmError (Q + Soundness.SetsRom.QV p hp n.depth * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (Extraction.SetsBase.BreaksInT p hp D n)
  exact hle.trans (rpm_det p hp D n A hA)

noncomputable def publicBad (D : ExactDecoder) (n : Count) (B : PublicAdversary p n.val) :=
  Pr{let z ← runAdversaryThen B fun a ↦
        Proof.Rom.Sets.familyVerifier p hp n.val n.depth (dgOf p n.val a.1, a.2)}[
    z.1.2 = true ∧ ¬ ∃ q s,
      Extraction.SetsBase.transcriptExtractIn p hp D n.depth (dgOf p n.val z.1.1.1) z.2 z.1.1.2 = some q ∧
      Verifier.Sets.stackOf (shape n.val) n.depth q = some s ∧
      (Extraction.SetsFull.PublicOK p n z.1.1.1 s ∨ Extraction.SetsFull.PathCollision p n z.1.1.1 s)]

theorem rpm_public (D : ExactDecoder) (n : Count) {B : PublicAdversary p n.val} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    publicBad p hp D n B ≤
      SetsInner.innerRom p hp n.val Q + rpmError (Q + Soundness.SetsRom.QV p hp n.depth * 4) := by
  have h := SetsInner.priced_innerExtractRpm_public p hp D n.val (legacy_tag p hp n) hB
  simp only [legacy_family p hp, legacy_public p n, legacy_transcript p hp D n] at h
  exact h

theorem public_all (D : ExactDecoder) (n : Count) {B : PublicAdversary p n.val} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    publicBad p hp D n B ≤ innerBound p hp n.val Q := by
  rw [innerBound, ite_eq_left (legacy_tag p hp n)]
  exact le_min (prEvent_le_one _) (rpm_public p hp D n hB)

end MldsaGkr.Security128.SetsFinal.Fixed
