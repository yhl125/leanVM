import MldsaGkr.Extraction.Bound
import MldsaGkr.Extraction.SetsFull.Public
import MldsaGkr.Extraction.SetsFull.Scheduled.Bound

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

theorem innerExtractRpm_public_all (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Bridge.Sets.Record p) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Proof.Rom.Sets.familyVerifier p hp n.val n.depth (dgOf p n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s,
        SetsBase.transcriptExtractIn p hp D n.depth (dgOf p n z.1.1.1) z.2 z.1.1.2 = some q ∧
        Verifier.Sets.stackOf (shape n.val) n.depth q = some s ∧ (PublicOK p n z.1.1.1 s ∨ PathCollision p n z.1.1.1 s)] ≤
      ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        5 * ((Q + 2 ^ 15 : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have h := Scheduled.innerExtractRpm_public_all p hp D n.val hB
  have hi := fixed_table_depth n.bounded
  simp only [Scheduled.fixed_family p hp, Scheduled.fixed_public p n, SetsBase.Scheduled.transcriptExtractIn,
    SetsBase.transcriptExtractIn, Scheduled.fixed_extractor p hp (depth_ge n.val) hi,
    Extraction.Scheduled.public_constant (hi.trans (by decide : 12 ≤ 13))] at h ⊢
  exact h

end MldsaGkr.Extraction.SetsFull
