import MldsaGkr.Soundness.SetsRom.Whir
import MldsaGkr.Extraction.SetsBase.Roots
import MldsaGkr.Extraction.Extractor

namespace MldsaGkr.Extraction.SetsBase
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)

open LeanVM OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

noncomputable def extractIn (D : ExactDecoder) (d : ℕ) (dg : Digest) (H : Bytes → Option Digest256)
    (keys : List Bytes) (F : KeccakState → Option KeccakState) (π : Proof) : Option (Column (17 + d)) :=
  (extractorReplayI p hp d dg π H F).bind fun u ↦
  (decWhirCut (17 + d) 1 (u.body.drop (mOff p hp d))).bind fun t ↦
  if hμ : laneBits ≤ 17 + d then
    (descendTraceL D (Soundness.SetsRom.codes p hp d) (rootWordsI H keys u.roots)
      (innerKnown p hp d u.known) t 0).bind fun T ↦
      if hm : T.1 = laneBits then some (tupleStack hμ (hm ▸ T.2)) else none
  else none

def GoodOut (n : Count) (dg : Digest) (o : Option (Column (17 + n.depth))) : Prop :=
  ∃ q s, o = some q ∧ Verifier.Sets.stackOf (shape n.val) n.depth q = some s ∧
    GoodSet p n.val (innerBytes dg) s

noncomputable def extractorIn (D : ExactDecoder) (d : ℕ) (dg : Digest) (c : KeccakCalls.QueryCache) (π : Proof) :=
  extractIn p hp D d dg (fun x ↦ c (.inl x)) (Extraction.supportKeys fun x ↦ c (.inl x)) (fun t ↦ c (.inr t)) π

/-- The agreement-set extractor on the statement, proof and adversary's answers. -/
noncomputable def innerExtractorAS (D : ExactDecoder) (n : ℕ) (dg : Digest) (π : Proof)
    (answers : KeccakCalls.QueryCache) : Option (Column (17 + depth n)) :=
  extractorIn p hp D (depth n) dg answers π

noncomputable def transcriptExtractIn (D : ExactDecoder) (d : ℕ) (dg : Digest) (T : PermutationTranscript) (π : Proof) :=
  extractIn p hp D d dg (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (RpmVcv.fwdF0 T) π

def BreaksIn (D : ExactDecoder) (n : Count)
    (z : ((Digest × Proof) × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) : Prop :=
  z.1.2 = true ∧ ¬ GoodOut p n z.1.1.1 (extractorIn p hp D n.depth z.1.1.1 z.2.2 z.1.1.2)

def BreaksInT (D : ExactDecoder) (n : Count)
    (z : ((Digest × Proof) × Bool) × PermutationTranscript) : Prop :=
  z.1.2 = true ∧ ¬ GoodOut p n z.1.1.1 (transcriptExtractIn p hp D n.depth z.1.1.1 z.2 z.1.1.2)

noncomputable def innerErrorRom (Q d : ℕ) : ℝ≥0∞ :=
  let v := Soundness.SetsRom.QV p hp d
  ((Q + v : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((5 * (Q + v) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    (liftError) + (v : ℝ≥0∞) *
      (rootCount p hp d * (2 ^ 256 : ℝ≥0∞)⁻¹)

noncomputable abbrev epsRomIn (n : Count) (Q : ℕ) := innerErrorRom p hp Q n.depth

end MldsaGkr.Extraction.SetsBase
