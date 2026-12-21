import MldsaGkr.Extraction.Scheduled.Compatibility
import MldsaGkr.Extraction.SetsFull.Bound

namespace MldsaGkr.Extraction.SetsFull.Scheduled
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

alias legacy_family := fixed_family
alias legacy_extractor := fixed_extractor
alias legacy_good := fixed_good
alias legacy_public := fixed_public

/-- Both readers consume the same full prover transcript, including inverse calls. -/
theorem legacy_transcript (D : ExactDecoder) (n : Count) (dg T π) :
    SetsBase.Scheduled.transcriptExtractIn p hp D n.depth dg T π =
      SetsBase.transcriptExtractIn p hp D n.depth dg T π :=
  fixed_extractor p hp (depth_ge n.val) (fixed_table_depth n.bounded) D dg _ _ _ π

theorem legacy_knowledgeSoundnessRomAS (D : ExactDecoder) (n : Count)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStepC (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[
      z.1.2 = true ∧ ¬ SetsBase.GoodOut p n z.1.1.1
        (SetsBase.innerExtractorAS p hp D n.val z.1.1.1 z.1.1.2 z.2.2)] ≤
      SetsBase.innerErrorRom p hp Q n.depth :=
  SetsFull.innerExtract_rom p hp D n A Q hA

theorem legacy_innerExtractRpm (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[SetsBase.BreaksInT p hp D n z] ≤
      SetsBase.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp n.depth * 4) :=
  SetsFull.innerExtractRpm p hp D n hB

theorem legacy_innerExtractRpm_public_all (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Bridge.Sets.Record p) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦ Proof.Rom.Sets.familyVerifier p hp n.val n.depth (SetsFull.dgOf p n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s, SetsBase.transcriptExtractIn p hp D n.depth (SetsFull.dgOf p n z.1.1.1) z.2 z.1.1.2 = some q ∧
        Verifier.Sets.stackOf (shape n.val) n.depth q = some s ∧ (SetsFull.PublicOK p n z.1.1.1 s ∨ SetsFull.PathCollision p n z.1.1.1 s)] ≤
      ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 + 5 * ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 :=
  SetsFull.innerExtractRpm_public_all p hp D n hB

end MldsaGkr.Extraction.SetsFull.Scheduled
