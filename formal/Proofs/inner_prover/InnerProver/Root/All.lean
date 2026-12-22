import InnerProver.Root.Canonical
import InnerProver.Root.Commit
import InnerProver.Root.Front
import InnerProver.Product.Complete
import MldsaGkr.Verifier.Program

namespace MldsaGkr.Prover
open Root
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (StackClaim)
open LeanVM.Protocol.Whir.Complete LeanVM.Prover
open MldsaGkr.Verifier (PointClaim)
open MldsaGkr.Reduction.ProductTreeStep (mle)
open MldsaGkr.Reduction.ProductTreeStep.Physical (rowLog)

def program (n : Nat) (D : D32) : VerifierProgram Bool :=
  MldsaGkr.Verifier.program n (generated (depth n)) (MldsaGkr.Verifier.pinDigest D)

/-- As for the later fragments, the caller supplies the canonical stack. -/
def rootScript (n : Nat) (g : WordStack n) : Script (PointClaim × E × List PointClaim) := do
  let p := depth n
  shapeScript n p
  let q := stackColumn p g
  Script.commitS (stackWordFast (16+p) 1 q.values.toArray)
  let z ← oodFast (16+p) q.values.toArray
  let products ← productScript p g
  return (z, products)

def rootProgram (n : Nat) : VerifierProgram (StackClaim × E × List PointClaim) := do
  let p := depth n
  VerifierProgram.require (validCount n)
  Verifier.shapeFrag n p
  root (generated p)
  let c ← Verifier.oodFrag p
  let products ← Verifier.productFrag p
  return (c, products)

/-- Factor the deployed program at the first row challenge, including its count guard. -/
theorem program_split (n : Nat) (D : D32) :
    program n D = (rootProgram n).bind fun (c, β, leaves) => do
      let p := depth n
      let opens ← Verifier.rowcheckFrag p β leaves
      let k ← Verifier.keccakFrag p
      let b8 ← Verifier.gadgetFrag p .eightButterflies
      let b4 ← Verifier.gadgetFrag p .fourButterflies
      let b1 ← Verifier.gadgetFrag p .oneButterfly
      let pw ← Verifier.gadgetFrag p .pw
      let (r,s) ← Verifier.lincheckFrag n p (Verifier.pinDigest D) opens k [b8,b4,b1,pw]
      let a ← Verifier.ringAFrag r s
      let b ← Verifier.ringBFrag k.point k.slices
      plainOpening (generated p) (Verifier.stackClaims p a b c)
      return true := by
  simp only [program, Verifier.program, rootProgram, Verifier.reducedClaims,
    VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.pure_eq,
    VerifierProgram.ret_bind]

theorem root_complete (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (D : D32) (g : WordStack n) (hg : Good n D g) :
    let p := depth n
    let q := stackColumn p (canonical n g)
    Follows (fun cs a b => cs = [stackCommit (16+p) 1 q] ∧
      OodTrue q a.1 b.1 ∧ a.2 = b.2 ∧
      List.Forall₂ (fun (t : Kind) (c : PointClaim) =>
        c.1.length = rowLog t + p ∧
        c.2 = mle c.1 (Proof.Protocol.leafTable (canonical n g) b.2.1 t)) kinds b.2.2)
      (rootScript n (canonical n g)) (rootProgram n) [] := by
  have valid := (sizeGuard_iff n).mpr ⟨lo, hi⟩
  have good := canonical_good n D g hg
  obtain ⟨_, _, _, _, tags, _⟩ := good_views n D _ good
  simp only [rootScript, rootProgram, VerifierProgram.bind_eq, VerifierProgram.require]
  rw [ite_eq_left valid, VerifierProgram.ret_bind]
  refine Follows.bind_of (shape_complete n (depth n) []) ?_
  rintro _ _ _ rfl
  refine Follows.bind_of (commit_complete n lo hi g []) ?_
  rintro _ _ _ rfl
  refine Follows.bind_of (ood_complete (depth n) (stackColumn _ (canonical n g)) _) ?_
  rintro _ _ _ ⟨rfl, ood⟩
  refine Follows.bind_of (product_complete _ (depth_ge n) (by have := valid.2; omega) _ tags _) ?_
  rintro _ _ _ ⟨rfl, eq, claims⟩
  exact Follows.ret_ret ⟨rfl, ood, eq, claims⟩

end MldsaGkr.Prover
