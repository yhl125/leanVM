import MldsaGkr.Extraction.Bound

namespace MldsaGkr.Extraction.Scheduled

open MldsaGkr.Bridge.StatementTree (Count Record)
open MldsaGkr.Verifier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.KeccakHash LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem legacy_family (n : Count) :
    MldsaGkr.familyVerifier n.val (scheduleFor n.val) = Proof.Rom.familyVerifier n.val n.depth :=
  fixed_family n

theorem legacy_extractor {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 12) (D : ExactDecoder) (dg H keys F π) :
    extractIn D p dg H keys F π = Extraction.extractIn D p dg H keys F π :=
  fixed_extractor lo hi D dg H keys F π

theorem legacy_good (n : Count) (dg o) :
    GoodOut n.val dg o ↔ Extraction.GoodOut n dg o :=
  fixed_good n dg o

theorem legacy_public (n : Count) (rows : Fin n.val → Record) (o) :
    PublicOut n.val rows o ↔ ∃ q s, o = some q ∧ stackOf n n.depth q = some s ∧
      (Extraction.PublicOK n rows s ∨ Extraction.PathCollision n rows s) :=
  fixed_public n rows o

theorem legacy_knowledgeSoundnessRomAS (D : ExactDecoder) (n : Count)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStepC (Proof.Rom.familyVerifier n.val n.depth)}[
      z.1.2 = true ∧ ¬ Extraction.GoodOut n z.1.1.1
        (Extraction.innerExtractorAS D n.val z.1.1.1 z.1.1.2 z.2.2)] ≤
      Extraction.innerErrorRom Q n.depth :=
  Extraction.innerExtract_rom D n A Q hA

theorem legacy_innerExtractRpm (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (Proof.Rom.familyVerifier n.val n.depth)}[Extraction.BreaksInT D n z] ≤
      Extraction.epsRomIn n Q + rpmError (Q + QV (generated n.depth) * 4) :=
  Extraction.innerExtractRpm D n hB

theorem legacy_innerExtractRpm_public_all (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦ Proof.Rom.familyVerifier n.val n.depth (Extraction.dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s, Extraction.transcriptExtractIn D n.depth (Extraction.dgOf n z.1.1.1) z.2 z.1.1.2 = some q ∧
        stackOf n n.depth q = some s ∧ (Extraction.PublicOK n z.1.1.1 s ∨ Extraction.PathCollision n z.1.1.1 s)] ≤
      ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 128 + 5 * ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) ^ 2 * 2⁻¹ ^ 256 :=
  Extraction.innerExtractRpm_public_all D n hB

end MldsaGkr.Extraction.Scheduled
