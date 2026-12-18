import MldsaGkr.Security128.Combined
import MldsaGkr.Extraction.Scheduled.Compatibility
import MldsaGkr.Soundness.FixedTableEveryN

/-! The legacy domain is the Count subtype. Transport the prices along the existing
    equalities of the actual programs, extractors and public outcomes. -/
namespace MldsaGkr.Security128.Fixed
open MldsaGkr.Extraction
open MldsaGkr.Bridge.StatementTree (Record)
set_option maxHeartbeats 2000000
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem full_log (n : Count) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    ∀ G ∈ [innerGoodRun n n.depth,goodCand n],
      PrFullLog A (Proof.Rom.familyVerifier n.val n.depth) (referenceEvent n G) ≤
        logFee (Q + QV (generated n.depth)) (price (subtotal n.depth)) := by
  intro G mem
  have event : acceptAndBadAt n.val (generated n.depth) G = referenceEvent n G := by
    funext z
    unfold acceptAndBadAt replayHistory referenceEvent deployedEvent
    simp only [fixed_table_program n.positive n.bounded]
  rw [← reference_family, ← event]
  have hs := fixed_table_checked n
  have hh := (n : HeaderShape).header
  have fee := paid (depth_ge n.val) ((fixed_table_depth n.bounded).trans (by decide : 12 ≤ 24))
  exact priced_rom_of_certificate n.val _ hs G (fixedGoalCert n mem) (fun _ => cert_start hh hs) _
    (fun d h => (group_discount n.val n.positive hh _ hs d h).trans fee) A Q hA

theorem rom (D : ExactDecoder) (n : Count) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (Proof.Rom.familyVerifier n.val n.depth)}[BreaksIn D n z] ≤ innerRom n.val Q := by
  rw [experiment_cache, prEvent_map]
  have h := priced_innerExtract_logged2 D n.val (Scheduled.legacy_tag n) A Q hA
  rw [Scheduled.fixed_family] at h
  simp only [Scheduled.fixed_good,
    Scheduled.fixed_extractor (depth_ge n.val) (fixed_table_depth n.bounded)] at h
  exact h

theorem rpm_det (D : ExactDecoder) (n : Count)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (Proof.Rom.familyVerifier n.val n.depth)}[BreaksInT D n z] ≤
      innerRom n.val Q + rpmError (Q + QV (generated n.depth) * 4) := by
  have h := priced_innerExtractRpm_det D n.val (Scheduled.legacy_tag n) A hA
  rw [Scheduled.fixed_family] at h
  have same : Scheduled.BreaksInT D n.val = BreaksInT D n := by
    funext z
    simp only [Scheduled.BreaksInT, BreaksInT, Scheduled.fixed_good,
      Scheduled.transcriptExtractIn, transcriptExtractIn,
      Scheduled.fixed_extractor (depth_ge n.val) (fixed_table_depth n.bounded)]
  rw [same] at h
  exact h

theorem rpm (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (Proof.Rom.familyVerifier n.val n.depth)}[BreaksInT D n z] ≤
      innerRom n.val Q + rpmError (Q + QV (generated n.depth) * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (BreaksInT D n)
  exact hle.trans (rpm_det D n A hA)

theorem rpm_public (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Proof.Rom.familyVerifier n.val n.depth (dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s,
        transcriptExtractIn D n.depth (dgOf n z.1.1.1) z.2 z.1.1.2 = some q ∧
        stackOf n n.depth q = some s ∧ (PublicOK n z.1.1.1 s ∨ PathCollision n z.1.1.1 s)] ≤
      innerRom n.val Q + rpmError (Q + QV (generated n.depth) * 4) := by
  have h := priced_innerExtractRpm_public D n.val (Scheduled.legacy_tag n) hB
  simp only [Scheduled.fixed_family, Scheduled.fixed_public, Scheduled.transcriptExtractIn,
    transcriptExtractIn,
    Scheduled.fixed_extractor (depth_ge n.val) (fixed_table_depth n.bounded)] at h ⊢
  exact h

theorem public_all (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Proof.Rom.familyVerifier n.val n.depth (dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s,
        transcriptExtractIn D n.depth (dgOf n z.1.1.1) z.2 z.1.1.2 = some q ∧
        stackOf n n.depth q = some s ∧ (PublicOK n z.1.1.1 s ∨ PathCollision n z.1.1.1 s)] ≤
      innerBound n.val Q := by
  have h := inner_all D (n := n.val) hB
  simp only [innerBad, Scheduled.fixed_family, Scheduled.fixed_public,
    Scheduled.transcriptExtractIn, transcriptExtractIn,
    Scheduled.fixed_extractor (depth_ge n.val) (fixed_table_depth n.bounded)] at h ⊢
  exact h

end MldsaGkr.Security128.Fixed
