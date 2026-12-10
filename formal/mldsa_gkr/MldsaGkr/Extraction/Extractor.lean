import MldsaGkr.Extraction.Roots
import LeanVM.Protocol.Rpm.ExtractF
import LeanVM.Protocol.Whir.Params.Slack

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)

open LeanVM OracleSpec
open scoped ENNReal

noncomputable def rootWordsI (H : Bytes → Option Digest256) (keys : List Bytes)
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) : List (ℕ × ℕ × Word) :=
  roots.map fun x ↦ (x.2.1, x.2.2.1, Extraction.committedWordC H keys x.1 x.2.1 x.2.2.1)

noncomputable def extractIn (D : NearDecoder) (p : ℕ) (dg : Digest) (H : Bytes → Option Digest256)
    (keys : List Bytes) (F : KeccakState → Option KeccakState) (π : Proof) : Option (Column (16 + p)) :=
  (extractorReplayI p dg π H F).bind fun u ↦
  (decWhirCut (16 + p) 1 (u.body.drop (mOff p))).bind fun t ↦
  if hμ : laneBits ≤ 16 + p then
    (descendTraceL D (codesOf (16 + p) 1) (rootWordsI H keys u.roots) (innerKnown p u.known) t 0).bind fun T ↦
      if hm : T.1 = laneBits then some (tupleStack hμ (hm ▸ T.2)) else none
  else none

def GoodOut (n : Count) (dg : Digest) (o : Option (Column (16 + n.depth))) : Prop :=
  ∃ q s, o = some q ∧ MldsaGkr.Verifier.stackOf n n.depth q = some s ∧ Bridge.InnerRelation.Good n (innerBytes dg) s

noncomputable def extractorIn (D : NearDecoder) (p : ℕ) (dg : Digest) (c : KeccakCalls.QueryCache) (π : Proof) :=
  extractIn D p dg (fun x ↦ c (.inl x)) (Extraction.supportKeys fun x ↦ c (.inl x)) (fun t ↦ c (.inr t)) π

/-- The agreement-set extractor on the statement, proof and adversary's answers. -/
noncomputable def innerExtractorAS (D : NearDecoder) (n : ℕ) (dg : Digest) (π : Proof)
    (answers : KeccakCalls.QueryCache) : Option (Column (16 + depth n)) :=
  extractorIn D (depth n) dg answers π

noncomputable def transcriptExtractIn (D : NearDecoder) (p : ℕ) (dg : Digest) (T : PermutationTranscript) (π : Proof) :=
  extractIn D p dg (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (Rpm.fwdF0 T) π

def BreaksIn (D : NearDecoder) (n : Count)
    (z : ((Digest × Proof) × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) : Prop :=
  z.1.2 = true ∧ ¬ GoodOut n z.1.1.1 (extractorIn D n.depth z.1.1.1 z.2.2 z.1.1.2)

def BreaksInT (D : NearDecoder) (n : Count)
    (z : ((Digest × Proof) × Bool) × PermutationTranscript) : Prop :=
  z.1.2 = true ∧ ¬ GoodOut n z.1.1.1 (transcriptExtractIn D n.depth z.1.1.1 z.2 z.1.1.2)

noncomputable def innerErrorRom (Q p : ℕ) : ℝ≥0∞ :=
  let v := QV (generated p)
  ((Q + v : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + ((5 * (Q + v) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    (liftError + (2 : ℝ≥0∞)⁻¹ ^ 122) + (v : ℝ≥0∞) * (rootCount p * (2 ^ 256 : ℝ≥0∞)⁻¹)

noncomputable abbrev epsRomIn (n : Count) (Q : ℕ) := innerErrorRom Q n.depth

end MldsaGkr.Extraction
