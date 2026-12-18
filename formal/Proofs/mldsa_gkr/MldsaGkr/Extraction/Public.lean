import MldsaGkr.Extraction.Rpm
import MldsaGkr.Extraction.Scheduled.Public

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal
open MldsaGkr.Bridge.Records (Stack readField)
open MldsaGkr.Bridge.StatementTree (Record digest verifierRows decoded decodedRows leaves statementPath CollisionOn keccak256)
open MldsaGkr.Bridge.BatchConclusion (realPosition)
open MLDSA.Spec (verify BytesToBits)

def dgOf (n : Count) (rows : Fin n.val → Record) : Digest :=
  pinDigest (digest keccak256 n (verifierRows n rows))

def PublicOK (n : Count) (rows : Fin n.val → Record) (g : Stack n.size) : Prop :=
  (∀ i : Fin n.size, decoded n g i = verifierRows n rows i.val) ∧
    ∀ j : Fin n.val,
      let sig := readField g (realPosition n j) .sig
      verify ⟨(rows j).pk.toArray⟩ (BytesToBits ⟨(rows j).msg.toArray⟩) ByteArray.empty sig = true ∧
        (sig.extract 0 32).data = (rows j).sigPrefix.toArray

def PathCollision (n : Count) (rows : Fin n.val → Record) (g : Stack n.size) : Prop :=
  ∃ i, i < n.size ∧ CollisionOn keccak256
    (statementPath keccak256 n (leaves n (decodedRows n g)) i)
    (statementPath keccak256 n (leaves n (verifierRows n rows)) i)

theorem Scheduled.fixed_public (n : Count) (rows : Fin n.val → Record) (o) :
    Scheduled.PublicOut n.val rows o ↔ ∃ q s, o = some q ∧ stackOf n n.depth q = some s ∧
      (Extraction.PublicOK n rows s ∨ Extraction.PathCollision n rows s) := by
  have hs (q : Column (16+n.depth)) : stackOf n n.depth q = some (sized n.val (stackWords q)) :=
    stackOf_generic n.val q
  simp only [Scheduled.PublicOut, hs, Option.some.injEq, exists_and_left, exists_eq_left']
  rfl

theorem innerExtractRpm_public (D : ExactDecoder) (n : Count)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n.val → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Proof.Rom.familyVerifier n.val n.depth (dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ ∃ q s,
        transcriptExtractIn D n.depth (dgOf n z.1.1.1) z.2 z.1.1.2 = some q ∧
        stackOf n n.depth q = some s ∧ (PublicOK n z.1.1.1 s ∨ PathCollision n z.1.1.1 s)] ≤
      epsRomIn n Q + rpmError (Q + QV (generated n.depth) * 4) := by
  have h := Scheduled.innerExtractRpm_public D n.val (Scheduled.legacy_tag n) hB
  apply LE.le.trans _ (add_le_add (Scheduled.legacy_exact n Q) le_rfl)
  simp only [Scheduled.fixed_family, Scheduled.fixed_public, Scheduled.transcriptExtractIn,
    transcriptExtractIn,
    Scheduled.fixed_extractor (depth_ge n.val) (fixed_table_depth n.bounded)] at h ⊢
  exact h

end MldsaGkr.Extraction
