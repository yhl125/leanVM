import MldsaGkr.Extraction.Public
import MldsaGkr.Extraction.Scheduled.Bound

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal
open MldsaGkr.Bridge.StatementTree (Record)

theorem Scheduled.public_constant {p : ℕ} (h : p ≤ 13) : 2 ^ max 15 (p + 2) = (2 ^ 15 : ℕ) := by
  rw [max_eq_left (by lia)]

theorem innerExtractRpm_public_all (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Proof.Rom.familyVerifier n.val n.depth (dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s,
        transcriptExtractIn D n.depth (dgOf n z.1.1.1) z.2 z.1.1.2 = some q ∧
        stackOf n n.depth q = some s ∧ (PublicOK n z.1.1.1 s ∨ PathCollision n z.1.1.1 s)] ≤
      ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        5 * ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have h := Scheduled.innerExtractRpm_public_all D n.val hB
  have hi := fixed_table_depth n.bounded
  simp only [Scheduled.fixed_family, Scheduled.fixed_public, Scheduled.transcriptExtractIn,
    transcriptExtractIn, Scheduled.fixed_extractor (depth_ge n.val) hi,
    Scheduled.public_constant (hi.trans (by decide : 12 ≤ 13))] at h ⊢
  exact h

end MldsaGkr.Extraction
