import MldsaGkr.Verifier.Front
import LeanVM.Protocol.Whir.Complete.Opening
import LeanVM.Prover.Mle
import Spec.Prover.Prove

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.EndToEnd LeanVM.Prover

def shapeScript (n p : Nat) : Script Unit :=
  Script.sendList [eOfNat n, eOfNat p, 1, 1]

theorem shape_complete (n p : Nat) (cs : Commits) :
    Follows (fun cs' _ _ => cs' = cs) (shapeScript n p) (Verifier.shapeFrag n p) cs := by
  rw [← Script.bind_ret (shapeScript n p)]
  unfold shapeScript Verifier.shapeFrag
  refine Follows.bind_of (Follows.sendList_readN cs [eOfNat n, eOfNat p, 1, 1]) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  exact Follows.ret_require rfl rfl

/-- Keep the point for the prover and the corresponding weight for the verifier. -/
def OodTrue {μ : Nat} (q : Column μ) (z : Verifier.PointClaim) (c : StackClaim) : Prop :=
  z.1.length = μ ∧ z.2 = mleK q.values.toArray z.1 ∧ c = (eqEval z.1, z.2) ∧
    StackClaim.Holds μ c q ∧ IsMultilinearFn μ c.1

-- LeanVM/Prover/Assemble.mleK_stack, stated directly as the WHIR claim.
private theorem mleK_holds {μ : Nat} (q : Column μ) (z : List E) (hz : z.length = μ) :
    StackClaim.Holds μ (eqEval z, mleK q.values.toArray z) q := by
  simp only [StackClaim.Holds, mleK_eq]
  rw [multilinearEval_eq_sum μ _ z (by simp) hz, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs : (x : Nat) < q.values.toArray.size := by simp
  rw [mul_comm, eqEval_comm, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    Array.getElem_toList]
  simp only [Vector.getD, Array.getD, hs, ↓reduceDIte]
  rfl

theorem ood_complete (p : Nat) (q : Column (16+p)) (cs : Commits) :
    Follows (fun cs' z c => cs' = cs ∧ OodTrue q z c)
      (oodFast (16+p) q.values.toArray) (Verifier.oodFrag p) cs := by
  unfold oodFast Verifier.oodFrag readOod
  refine Follows.bind_of (Follows.sampleN_sampleN cs (16+p)) ?_
  rintro cs₁ z _ ⟨rfl, rfl, hz⟩
  refine Follows.bind_of (Follows.sendE_readE _ cs₁) ?_
  rintro _ _ _ ⟨rfl, rfl⟩
  have hm := isMultilinearFn_eqEval z
  rw [hz] at hm
  exact Follows.ret_ret ⟨rfl, hz, rfl, rfl, mleK_holds q z hz, hm⟩

end MldsaGkr.Prover
