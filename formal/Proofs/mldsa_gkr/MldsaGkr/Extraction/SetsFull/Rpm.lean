import MldsaGkr.Extraction.Rpm
import MldsaGkr.Extraction.SetsFull.Scheduled.Rpm

namespace MldsaGkr.Extraction.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.Protocol.Rom LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

theorem innerExtractRpm_det (D : ExactDecoder) (n : Count)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[SetsBase.BreaksInT p hp D n z] ≤
      SetsBase.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp n.depth * 4) := by
  have h := Scheduled.innerExtractRpm_det p hp D n.val (Scheduled.legacy_tag p hp n) A hA
  rw [Scheduled.fixed_family p hp] at h
  have same : SetsBase.Scheduled.BreaksInT p hp D n.val = SetsBase.BreaksInT p hp D n := by
    funext z
    simp only [SetsBase.Scheduled.BreaksInT, SetsBase.BreaksInT, Scheduled.fixed_good p n,
      SetsBase.Scheduled.transcriptExtractIn, SetsBase.transcriptExtractIn,
      Scheduled.fixed_extractor p hp (depth_ge n.val) (fixed_table_depth n.bounded)]
  rw [same] at h
  exact h.trans (add_le_add (Scheduled.legacy_exact p hp n Q) le_rfl)

theorem innerExtractRpm (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[SetsBase.BreaksInT p hp D n z] ≤
      SetsBase.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp n.depth * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (SetsBase.BreaksInT p hp D n)
  exact hle.trans (innerExtractRpm_det p hp D n A hA)

end MldsaGkr.Extraction.SetsFull
