import MldsaGkr.Proof.Protocol.Assemble
import MldsaGkr.Proof.Protocol.Physical.Coverage
import MldsaGkr.Proof.Opening.Sets.Rings

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (ringAFrag ringBFrag)
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
noncomputable section
variable (p : Params) (hp : Wide p)

def actualRings (d : Nat) (v : SliceData) : VerifierProgram (List StackClaim) := do
  let (o,ra,sa,rb,sb) := v
  let a ← ringAFrag ra sa
  let b ← ringBFrag rb sb
  return Verifier.Sets.stackClaims (variant p hp) d a b o

theorem reduce_split (n d : Nat) (x : Verifier.Digest) :
    Verifier.Sets.reducedClaims (variant p hp) n d x =
      (Physical.toRingA p hp n d x).bind (actualRings p hp d) := by
  delta Verifier.Sets.reducedClaims Physical.toRingA Physical.frontData Physical.rowKeccak
    actualRings Physical.familyInputs Physical.families Verifier.Sets.families
  simp only [List.mapM_cons,List.mapM_nil,VerifierProgram.bind_eq,VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc,VerifierProgram.ret_bind]

end
end MldsaGkr.Proof.Protocol.Indexed
