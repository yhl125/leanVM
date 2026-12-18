import MldsaGkr.Proof.Protocol.Coverage
import MldsaGkr.Proof.Protocol.RingClaims
namespace MldsaGkr.Proof.Protocol

variable {β : Type}

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

def actualRings (p : Nat) (v : SliceData) : VerifierProgram (List StackClaim) := do
  let (o,ra,sa,rb,sb) := v
  let a ← ringAFrag ra sa
  let b ← ringBFrag rb sb
  return stackClaims p a b o

end
end MldsaGkr.Proof.Protocol
