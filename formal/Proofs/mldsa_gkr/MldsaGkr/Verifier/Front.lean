import MldsaGkr.FrontWork
import MldsaGkr.Verifier.Data
import LeanVM.Protocol.EndToEnd.Sound.Moves

namespace MldsaGkr.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound

def shapeFrag (n p : Nat) : VerifierProgram Unit := do
  let xs ← readScalars 4
  require (xs = [eOfNat n, eOfNat p, 1, 1])

abbrev oodFrag (p : Nat) := readOod (16 + p)
abbrev PointClaim := List E × E

def productLevels : Nat → PointClaim → VerifierProgram PointClaim
  | 0, c => return c
  | n + 1, (point, claim) => do
    let (x, v) ← sumcheck claim 3 (point.map some)
    let lo ← readScalar
    let hi ← readScalar
    require (lo * hi = v)
    let y ← sampleChallenge
    productLevels n (y :: x, lo + y * (lo + hi))

def productFrag (p : Nat) : VerifierProgram (E × List PointClaim) := do
  grindProofOfWork (grindingBits (2^p * 5720))
  let β ← sampleChallenge
  let roots ← readScalars 6
  require (prodE (roots.take 3) = prodE (roots.drop 3))
  let leaves ← (Data.productRhos.zip roots).mapM fun (rho, value) =>
    productLevels (rho + p) ([], value)
  return (β, leaves)

structure KeccakResult where
  inst : List E
  out : List E
  point : List E
  slices : List E

def laneClaim (a out : List E) : List E × E :=
  let w := (eqKernel a).take 25
  (keccakOutputWeights w, dot w out)

def keccakFrag (p : Nat) : VerifierProgram KeccakResult := do
  grindProofOfWork (grindingBits (p + 7))
  let inst ← sampleChallenges (p + 7)
  let out ← readScalars 25
  let a ← sampleChallenges 5
  let (point, slices) ← verifyKeccak (p + 7) inst (laneClaim a out) ([], 0)
  return ⟨inst, out, point, slices⟩

abbrev ringAFrag (r s : List E) := ringSwitch r s
abbrev ringBFrag (r s : List E) := ringSwitch r s

def stackClaims (p : Nat) (a b : E × (List E → E)) (outOfDomain : StackClaim) : List StackClaim :=
  [(fun x => (x.drop (p + 13)).foldl (fun v e => v * (1 + e)) (b.2 (x.take (p + 13))), b.1),
    (a.2, a.1), outOfDomain]

abbrev openingFrag (p : Nat) (claims : List StackClaim) :=
  verifyStackedOpening (16 + p) 1 claims

end MldsaGkr.Verifier
