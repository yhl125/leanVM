import MldsaGkr.Proof.Protocol.LinearChallenges
import MldsaGkr.Proof.Protocol.LinearKernel
import MldsaGkr.Proof.Protocol.SelectionLayer
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
noncomputable section

scoped macro "rawLinear" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.linearAt))

def nativeLinear (b : Bool) (n p : Nat) (d : Verifier.Digest) (k : KeccakResult) (os : List RowOpening)
    (cs : List (GadgetClaim × List E)) (τ y : List E) (t : E) (r : List E) :=
  rawLinear b n p d k os cs τ y (powers t Data.thetaExponents.length).toArray r

def sliceMsg (s : List E) (k : Fin 64) := s.getD k.val 0

/-- The executable linear check with a public sparse matrix compiled before its first challenge. -/
def linearMatrixSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Verifier.Subject) (hp : n.depth ≤ 53) (d : Verifier.Digest)
    (q : Keccak.Candidate n) (keep : Prop) (os : List RowOpening) (k : KeccakResult)
    (cs : List (GadgetClaim × List E)) (rows : Claims (SparseRow E n.depth) n.depth)
    (pub : ∀ (xs : List E) (t : E), xs.length = 20+n.depth →
      nativeLinear true n.val n.depth d k os cs (xs.take 20) (xs.drop 20) t [] =
      combined rows (fun i => xs.getD i.val 0) t none)
    (mat : ∀ (τ y r : List E) (t : E), τ.length = 20 → y.length = n.depth → r.length = 22+n.depth →
      nativeLinear false n.val n.depth d k os cs τ y t r = coefficient (fun i => r.getD i.val 0)
        (combined rows (fun i => (τ++y).getD i.val 0) t)) :
    Spec (lincheckFrag n.val n.depth d os k cs)
      (fun _ => keep ∨ ∃ t, FalseTerm (selectedStack n q) (targets rows) (truths (selectedStack n q) rows) t)
      (fun (r,s) _ => r.length = 16+n.depth ∧ s.length = 64 ∧
        (keep ∨ slices (n.depth+10) r q ≠ sliceMsg s)) εmsg (linearLead n.depth) T := by
  let code := fun τ y t => nativeLinear true n.val n.depth d k os cs τ y t []
  let tail := fun (v : List E × List E × E × List E × E) => do
    let (τ,y,t,r,c) := v
    let ss ← readScalars 64
    require (nativeLinear false n.val n.depth d k os cs τ y t r * dot (eqKernel (r.take 6)) ss = c)
    return (r.drop 6,ss)
  have exec : lincheckFrag n.val n.depth d os k cs = (linearChallenges n.depth code).bind tail := by
    unfold lincheckFrag linearChallenges
    simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
    rfl
  rw [exec]
  apply (linearChallengesSpecAll hp keep (selectedStack n q) rows code pub).bind'
  rintro ⟨τ,y,t,r,c⟩
  let M := combined rows (fun i => (τ++y).getD i.val 0) t
  let P := τ.length=20 ∧ y.length=n.depth ∧ r.length=22+n.depth ∧ (keep ∨
    c ≠ MvPolynomial.eval (fun i => r.getD i.val 0) (productPoly (selectedStack n q) (fun j => M (some j))))
  apply (readNSuccSpec (fun _ => P) (fun _ _ h => h) hT 63).bind'
  intro ss
  let post := (r.drop 6).length = 16+n.depth ∧ ss.length=64 ∧ (keep ∨ slices (n.depth+10) (r.drop 6) q ≠ sliceMsg ss)
  apply (Spec.require (Post := fun _ _ => post) _).bind'
  · intro _
    exact (Spec.ret (r.drop 6,ss)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · rintro _ ⟨hs,hτ,hy,hr,failure⟩ pass
    refine ⟨by simp [hr]; lia, hs, failure.imp_right fun bad => ?_⟩
    let x := fun i : Fin (roundCount n.depth) => r.getD i.val 0
    have full : List.ofFn x = r := ofFn_getD (by rw [hr]; unfold roundCount wordDim; lia)
    have sent : List.ofFn (sliceMsg ss) = ss := ofFn_getD hs
    have test := linear_final_slices n q (fun j => M (some j)) x c (sliceMsg ss) bad
    rw [full,sent] at test
    apply test
    rw [←coefficient_eq,←mat τ y r t hτ hy hr]
    exact pass

end
end MldsaGkr.Proof.Protocol

