import MldsaGkr.Proof.Protocol.LinearTerminal
import MldsaGkr.Proof.Protocol.Physical.LinearChallenges
import MldsaGkr.Proof.Protocol.Physical.LinearKernel
import MldsaGkr.Proof.Protocol.Physical.SelectionLayer
import MldsaGkr.Proof.Protocol.Physical.FinalSlices

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
noncomputable section

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open Verifier.Sets (Candidate Subject)
variable (V : Variant)

def nativeLinear (b : Bool) (n p : Nat) (d : Verifier.Digest) (k : KeccakResult) (os : List RowOpening)
    (cs : List (GadgetClaim × List E)) (τ y : List E) (t : E) (r : List E) :=
  Verifier.Sets.linearAt V b n p d k os cs τ y (powers t (Verifier.Sets.Data.thetaExponents V).length).toArray r

variable (a : Params) (ha : Wide a)

/-- The executable linear check with a public sparse matrix compiled before its first challenge. -/
def linearMatrixSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Subject (variant a ha)) (hp : n.depth ≤ 23) (d : Verifier.Digest)
    (q : Candidate n.toShape) (keep : Prop) (os : List RowOpening) (k : KeccakResult)
    (cs : List (GadgetClaim × List E)) (rows : Claims (variant a ha) n.depth)
    (pub : ∀ (xs : List E) (t : E), xs.length = 20+n.depth →
      nativeLinear (variant a ha) true n.val n.depth d k os cs (xs.take 20) (xs.drop 20) t [] =
      combined rows (fun i => xs.getD i.val 0) t none)
    (mat : ∀ (τ y r : List E) (t : E), τ.length = 20 → y.length = n.depth → r.length = 23+n.depth →
      nativeLinear (variant a ha) false n.val n.depth d k os cs τ y t r = coefficient (fun i => r.getD i.val 0)
        (combined rows (fun i => (τ++y).getD i.val 0) t)) :
    Spec (Verifier.Sets.lincheckFrag (variant a ha) n.val n.depth d os k cs)
      (fun _ => keep ∨ ∃ t, FalseTerm (selectedStack a ha n q) rows t)
      (fun (r,s) _ => r.length = 17+n.depth ∧ s.length = 64 ∧
        (keep ∨ slices (n.depth+11) r q ≠ sliceMsg s)) εmsg (linearLead (variant a ha) n.depth) T := by
  let code := fun τ y t => nativeLinear (variant a ha) true n.val n.depth d k os cs τ y t []
  let tail := fun (v : List E × List E × E × List E × E) => do
    let (τ,y,t,r,c) := v
    let ss ← readScalars 64
    require (nativeLinear (variant a ha) false n.val n.depth d k os cs τ y t r * dot (eqKernel (r.take 6)) ss = c)
    return (r.drop 6,ss)
  have exec : Verifier.Sets.lincheckFrag (variant a ha) n.val n.depth d os k cs = (linearChallenges n.depth code).bind tail := by
    delta Verifier.Sets.lincheckFrag linearChallenges
    simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
    rfl
  rw [exec]
  apply (linearChallengesSpecAll (variant a ha) hp keep (selectedStack a ha n q) rows code pub).bind'
  rintro ⟨τ,y,t,r,c⟩
  let M := combined rows (fun i => (τ++y).getD i.val 0) t
  let P := τ.length=20 ∧ y.length=n.depth ∧ r.length=23+n.depth ∧ (keep ∨
    c ≠ MvPolynomial.eval (fun i => r.getD i.val 0) (productPoly (selectedStack a ha n q) (fun j => M (some j))))
  apply (readNSuccSpec (fun _ => P) (fun _ _ h => h) hT 63).bind'
  intro ss
  let post := (r.drop 6).length = 17+n.depth ∧ ss.length=64 ∧ (keep ∨ slices (n.depth+11) (r.drop 6) q ≠ sliceMsg ss)
  apply (Spec.require (Post := fun _ _ => post) _).bind'
  · intro _
    exact (Spec.ret (r.drop 6,ss)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · rintro _ ⟨hs,hτ,hy,hr,failure⟩ pass
    refine ⟨by simp [hr]; lia, hs, failure.imp_right fun bad => ?_⟩
    let x := fun i : Fin (roundCount n.depth) => r.getD i.val 0
    have full : List.ofFn x = r := ofFn_getD (by rw [hr]; unfold roundCount wordDim; lia)
    have sent : List.ofFn (sliceMsg ss) = ss := ofFn_getD hs
    have test := linear_final_slices a ha n q (fun j => M (some j)) x c (sliceMsg ss) bad
    rw [full,sent] at test
    apply test
    rw [←coefficient_eq,←mat τ y r t hτ hy hr]
    exact pass

end
end MldsaGkr.Proof.Protocol.Physical
