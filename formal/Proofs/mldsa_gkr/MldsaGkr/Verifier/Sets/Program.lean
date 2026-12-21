import MldsaGkr.Verifier.Sets.Linear
import MldsaGkr.Profiles.Commitments

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

def reducedClaims (v : Variant) (n p : Nat) (d : Digest256) : VerifierProgram (List StackClaim) := do
  let outOfDomain ← oodFrag p
  let (β, leaves) ← productFrag v p
  let opens ← rowcheckFrag v p β leaves
  let k ← keccakFrag v p
  let b16 ← gadgetFrag v p .sixteen
  let b8 ← gadgetFrag v p .eight
  let b1 ← gadgetFrag v p .single
  let pw ← gadgetFrag v p .pointwise
  let (r,s) ← lincheckFrag v n p d opens k [b16,b8,b1,pw]
  let a ← ringAFrag r s
  let b ← ringBFrag k.point k.slices
  return stackClaims v p a b outOfDomain

def front (v : Variant) (n : Nat) (s : Schedule (depth n)) (d : Digest256) := do
  shapeFrag n (depth n)
  Profiles.rootFor 17 (layout v).words s
  reducedClaims v n (depth n) d

def program (v : Variant) (n : Nat) (d : Digest256) : VerifierProgram Bool :=
  dispatch v n fun s => do
    let cs ← front v n s d
    Profiles.openingFor 17 s cs
    return true

theorem program_off_tag {v : Variant} {n : Nat} (bad : n = 0 ∨ maxCount v < n)
    (d : Digest256) : program v n d = .fail := reject_size bad _

theorem reject65 {n : Nat} (bad : n = 0 ∨ 8388608 < n) (d : Digest256) :
    program .dsa65 n d = .fail := program_off_tag bad d

theorem reject87 {n : Nat} (bad : n = 0 ∨ 4194304 < n) (d : Digest256) :
    program .dsa87 n d = .fail := program_off_tag bad d

end MldsaGkr.Verifier.Sets
