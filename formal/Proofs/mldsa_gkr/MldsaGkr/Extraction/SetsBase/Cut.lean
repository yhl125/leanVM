import MldsaGkr.Extraction.Cut
import MldsaGkr.Soundness.SetsRom.Queries

namespace MldsaGkr.Extraction.SetsBase
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Protocol.EndToEnd.Sound

variable (p : Params) (hp : Wide p)

def skFront (d : Nat) : List Op :=
  List.replicate 4 .read ++ skCommitStack (17+d) 1 (Profiles.layout (variant p hp)).live ++
    (Verifier.Sets.reduceOps (variant p hp) d).map opOf

def skInner (d : Nat) : List Op := skFront p hp d ++ ([.sample] ++ skWhir (17+d) 1)

def mOff (d : Nat) : Nat := (skFront p hp d).length + 1

end MldsaGkr.Extraction.SetsBase
