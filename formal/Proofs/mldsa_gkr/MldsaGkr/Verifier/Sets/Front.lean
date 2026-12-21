import MldsaGkr.Verifier.Sets.Data
import MldsaGkr.Verifier.Sets.Size
import MldsaGkr.Verifier.ShapeGkr
import MldsaGkr.Verifier.ShapeGadget

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

abbrev oodFrag (p : Nat) := readOod (17+p)
abbrev rootFrag (v : Variant) (p : Nat) := commitStack (17+p) 1 (layout v).live
abbrev openingFrag (p : Nat) (cs : List StackClaim) := verifyStackedOpening (17+p) 1 cs

def productFrag (v : Variant) (p : Nat) : VerifierProgram (E × List PointClaim) := do
  grindProofOfWork (grindingBits (2^p * (layout v).degree))
  let β ← sampleChallenge
  let roots ← readScalars 6
  require (prodE (roots.take 3) = prodE (roots.drop 3))
  let leaves ← ((Data.productRhos v).zip roots).mapM fun (rho, value) =>
    productLevels (rho + p) ([], value)
  return (β, leaves)

def laneHeight (v : Variant) (p : Nat) := p + (layout v).keccakLog

abbrev height (v : Variant) (n : Bridge.StatementTree.Shape) := laneHeight v n.depth

-- The shared lane verifier uses seven local bits in addition to its argument.
def laneArg (v : Variant) (p : Nat) := p + ((layout v).keccakLog - 7)
theorem lane_height (v : Variant) (p : Nat) : laneArg v p + 7 = laneHeight v p := by
  cases v <;> rfl

abbrev keccakFrag (v : Variant) (p : Nat) := Verifier.keccakFrag (laneArg v p)

theorem keccak_eq (v : Variant) (p : Nat) :
    keccakFrag v p = (do
      grindProofOfWork (grindingBits (laneHeight v p))
      let inst ← sampleChallenges (laneHeight v p)
      let out ← readScalars 25
      let a ← sampleChallenges 5
      let (point, slices) ← verifyKeccak (laneHeight v p) inst (laneClaim a out) ([], 0)
      return ⟨inst, out, point, slices⟩) := by
  delta keccakFrag Verifier.keccakFrag
  rw [lane_height]

def claimB (v : Variant) (p : Nat) (b : E × (List E → E)) : StackClaim :=
  let k := laneHeight v p + 6
  (fun x => (x.drop k).foldl (fun z e => z * (1 + e)) (b.2 (x.take k)), b.1)

def stackClaims (v : Variant) (p : Nat) (a b : E × (List E → E)) (outside : StackClaim) :=
  [claimB v p b, (a.2, a.1), outside]

end MldsaGkr.Verifier.Sets
