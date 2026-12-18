import MldsaGkr.Proof.Opening.Rings

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open VerifierProgram
noncomputable section

def ringClaims (p : Nat) (ra rb : List E) (sa sb : Fin 64 → E) (o : StackClaim) :
    VerifierProgram (List StackClaim) := do
  let a ← ringAFrag ra (List.ofFn sa)
  let b ← ringBFrag rb (List.ofFn sb)
  return stackClaims p a b o

end
end MldsaGkr.Proof.Protocol
