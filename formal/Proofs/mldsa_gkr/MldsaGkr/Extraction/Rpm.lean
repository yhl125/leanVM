import MldsaGkr.Extraction.Scheduled.Rpm

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem innerExtractRpm_det (D : ExactDecoder) (n : Count)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (Proof.Rom.familyVerifier n.val n.depth)}[BreaksInT D n z] ≤
      epsRomIn n Q + rpmError (Q + QV (generated n.depth) * 4) := by
  have h := Scheduled.innerExtractRpm_det D n.val (Scheduled.legacy_tag n) A hA
  rw [Scheduled.fixed_family] at h
  have same : Scheduled.BreaksInT D n.val = BreaksInT D n := by
    funext z
    simp only [Scheduled.BreaksInT, BreaksInT, Scheduled.fixed_good,
      Scheduled.transcriptExtractIn, transcriptExtractIn,
      Scheduled.fixed_extractor (depth_ge n.val) (fixed_table_depth n.bounded)]
  rw [same] at h
  exact h.trans (add_le_add (Scheduled.legacy_exact n Q) le_rfl)

theorem innerExtractRpm (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (Proof.Rom.familyVerifier n.val n.depth)}[BreaksInT D n z] ≤
      epsRomIn n Q + rpmError (Q + QV (generated n.depth) * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (BreaksInT D n)
  exact hle.trans (innerExtractRpm_det D n A hA)

end MldsaGkr.Extraction
