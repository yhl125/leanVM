import MldsaGkr.Extraction.Cut
import MldsaGkr.Proof.Rom.Seeds
import LeanVM.Protocol.EndToEnd.Sound.SkelTargets
import LeanVM.Protocol.EndToEnd.Sound.AgreementExtractor

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)

structure UpToI where
  body : List Ev
  known : ℕ
  roots : List (Digest256 × ℕ × ℕ × ℕ)

def replayUpToI (F : KeccakState → Option KeccakState) (p : ℕ) (s : VerifierProgramState) : Option UpToI :=
  let u := skelReplayUpTo F (skInner p) [] s
  (skelBlind u.2.1 u.2.2.proof u.2.2.roots).map fun b ↦ ⟨u.1 ++ b.1, u.1.length, b.2.2⟩

def innerKnown (p k : ℕ) : ℕ :=
  match Whir.ladder (16 + p) 1 with
  | some config => levelsKnown (16 + p) 0 0 config (k - mOff p)
  | none => 0

def extractorReplayI (p : ℕ) (dg : Digest) (π : Proof) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) : Option UpToI :=
  match (Proof.Rom.innerSeed dg).run H F with
  | some seed => replayUpToI F p (startState π seed)
  | none => (skelBlind (skInner p) π []).map fun b ↦ ⟨b.1,0,b.2.2⟩

end MldsaGkr.Extraction
