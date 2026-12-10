import MldsaGkr.Soundness.History
import MldsaGkr.Extraction.Scheduled.Roots
import MldsaGkr.Extraction.Extractor
import LeanVM.Protocol.Rpm.ExtractF
import LeanVM.Protocol.Whir.Params.Slack

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM OracleSpec
open scoped ENNReal

noncomputable def extractIn (D : NearDecoder) (p : ℕ) (dg : Digest) (H : Bytes → Option Digest256)
    (keys : List Bytes) (F : KeccakState → Option KeccakState) (π : Proof) : Option (Column (16 + p)) :=
  (extractorReplayI p dg π H F).bind fun u ↦
  (WhirExt.decWhirCutS (generated p) (u.body.drop (mOff p))).bind fun t ↦
  if hμ : laneBits ≤ 16 + p then
    (descendTraceL D (codes (generated p)) (rootWordsI H keys u.roots) (innerKnown p u.known) t 0).bind fun T ↦
      if hm : T.1 = laneBits then some (tupleStack hμ (hm ▸ T.2)) else none
  else none

theorem extractIn_keys_congr (D : NearDecoder) (p : ℕ) (dg : Digest) {H : Bytes → Option Digest256}
    {keys keys' : List Bytes} (hc : Extraction.MerkleProofs.KeysCover H keys)
    (hc' : Extraction.MerkleProofs.KeysCover H keys') (F : KeccakState → Option KeccakState) (π : Proof) :
    extractIn D p dg H keys F π = extractIn D p dg H keys' F π := by
  simp only [extractIn, rootWordsI, Extraction.committedWordC,
    Extraction.ExtractProofs.committedLeaves_keys_congr hc hc']

def GoodOut (n : ℕ) (dg : Digest) (o : Option (Column (16 + depth n))) : Prop :=
  ∃ q, o = some q ∧ Good n (innerBytes dg) (stackWords q)

noncomputable def extractorIn (D : NearDecoder) (p : ℕ) (dg : Digest) (c : KeccakCalls.QueryCache) (π : Proof) :=
  extractIn D p dg (fun x ↦ c (.inl x)) (Extraction.supportKeys fun x ↦ c (.inl x)) (fun t ↦ c (.inr t)) π

/-- The agreement-set extractor on the statement, proof and adversary's answers. -/
noncomputable def innerExtractorAS (D : NearDecoder) (n : ℕ) (dg : Digest) (π : Proof)
    (answers : KeccakCalls.QueryCache) : Option (Column (16 + depth n)) :=
  extractorIn D (depth n) dg answers π

noncomputable def transcriptExtractIn (D : NearDecoder) (p : ℕ) (dg : Digest) (T : PermutationTranscript) (π : Proof) :=
  extractIn D p dg (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (Rpm.fwdF0 T) π

def BreaksIn (D : NearDecoder) (n : ℕ)
    (z : ((Digest × Proof) × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) : Prop :=
  z.1.2 = true ∧ ¬ GoodOut n z.1.1.1 (extractorIn D (depth n) z.1.1.1 z.2.2 z.1.1.2)

def BreaksInT (D : NearDecoder) (n : ℕ)
    (z : ((Digest × Proof) × Bool) × PermutationTranscript) : Prop :=
  z.1.2 = true ∧ ¬ GoodOut n z.1.1.1 (transcriptExtractIn D (depth n) z.1.1.1 z.2 z.1.1.2)

noncomputable def innerErrorRom (Q p : ℕ) : ℝ≥0∞ :=
  let v := QV (generated p)
  ((Q + v : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 + ((5 * (Q + v) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    (WhirExt.liftErrorS (generated p) + (2 : ℝ≥0∞)⁻¹ ^ 122) + (v : ℝ≥0∞) * (rootCount p * (2 ^ 256 : ℝ≥0∞)⁻¹)

noncomputable abbrev epsRomIn (n : ℕ) (Q : ℕ) := innerErrorRom Q (depth n)

end MldsaGkr.Extraction.Scheduled
