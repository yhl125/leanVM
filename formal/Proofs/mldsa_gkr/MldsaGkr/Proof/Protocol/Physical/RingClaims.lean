import MldsaGkr.Proof.Opening.Rings
import MldsaGkr.Proof.Opening.Sets.Claims

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets
open MldsaGkr.Verifier (ringAFrag ringBFrag)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open VerifierProgram
noncomputable section

variable (p : Params) (hp : Wide p)

def ringClaims (d : Nat) (ra rb : List E) (sa sb : Fin 64 → E) (o : StackClaim) :
    VerifierProgram (List StackClaim) := do
  let a ← ringAFrag ra (List.ofFn sa)
  let b ← ringBFrag rb (List.ofFn sb)
  return stackClaims (variant p hp) d a b o

end
end MldsaGkr.Proof.Protocol.Physical
