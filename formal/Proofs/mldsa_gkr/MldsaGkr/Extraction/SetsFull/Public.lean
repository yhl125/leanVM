import MldsaGkr.Extraction.Public
import MldsaGkr.Extraction.SetsFull.Rpm
import MldsaGkr.Extraction.SetsFull.Scheduled.Public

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

abbrev dgOf (n : Count) := Scheduled.dgOf p n.val
abbrev PublicOK (n : Count) := PublicMatchesAndVerifiesSet p n.val
abbrev PathCollision (n : Count) := StatementPathCollisionSet p n.val

theorem Scheduled.fixed_public (n : Count) (rows : Fin n.val → Bridge.Sets.Record p) (o) :
    Scheduled.PublicOut p n.val rows o ↔ ∃ q s, o = some q ∧ Verifier.Sets.stackOf (shape n.val) n.depth q = some s ∧
      (PublicOK p n rows s ∨ PathCollision p n rows s) := by
  simp only [Scheduled.PublicOut, Soundness.SetsRom.stackOf_generic, Option.some.injEq,
    exists_and_left, exists_eq_left']

theorem innerExtractRpm_public (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Bridge.Sets.Record p) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Proof.Rom.Sets.familyVerifier p hp n.val n.depth (dgOf p n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s,
        SetsBase.transcriptExtractIn p hp D n.depth (dgOf p n z.1.1.1) z.2 z.1.1.2 = some q ∧
        Verifier.Sets.stackOf (shape n.val) n.depth q = some s ∧ (PublicOK p n z.1.1.1 s ∨ PathCollision p n z.1.1.1 s)] ≤
      SetsBase.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp n.depth * 4) := by
  have h := Scheduled.innerExtractRpm_public p hp D n.val (Scheduled.legacy_tag p hp n) hB
  apply LE.le.trans _ (add_le_add (Scheduled.legacy_exact p hp n Q) le_rfl)
  simp only [Scheduled.fixed_family p hp, Scheduled.fixed_public p n, SetsBase.Scheduled.transcriptExtractIn,
    SetsBase.transcriptExtractIn,
    Scheduled.fixed_extractor p hp (depth_ge n.val) (fixed_table_depth n.bounded)] at h ⊢
  exact h

end MldsaGkr.Extraction.SetsFull
