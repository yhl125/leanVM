import MldsaGkr.Extraction.SetsBase.Cut
import MldsaGkr.Extraction.Replay

namespace MldsaGkr.Extraction.SetsBase
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.EndToEnd.Sound MldsaGkr.Verifier

variable (p : Params) (hp : Wide p)

def replayUpToI (F : KeccakState → Option KeccakState) (d : Nat) (s : VerifierProgramState) : Option UpToI :=
  let u := skelReplayUpTo F (skInner p hp d) [] s
  (skelBlind u.2.1 u.2.2.proof u.2.2.roots).map fun b ↦ ⟨u.1 ++ b.1, u.1.length, b.2.2⟩

def innerKnown (d k : Nat) : Nat :=
  match Whir.ladder (17+d) 1 with
  | some cfg => levelsKnown (17+d) 0 0 cfg (k - mOff p hp d)
  | none => 0

def extractorReplayI (d : Nat) (dg : Digest) (π : Proof) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) : Option UpToI :=
  match (Proof.Rom.Sets.innerSeed p hp dg).run H F with
  | some seed => replayUpToI p hp F d (startState π seed)
  | none => (skelBlind (skInner p hp d) π []).map fun b ↦ ⟨b.1,0,b.2.2⟩

end MldsaGkr.Extraction.SetsBase
