import MldsaGkr.Verifier.MoveRules
import MldsaGkr.Proof.Protocol.ReturnShapes
import MldsaGkr.Verifier.Sets.Front

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant)
open MldsaGkr.Verifier (PointClaim productLevels sumcheckFit)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Verifier VerifierProgram
open MldsaGkr.Reduction
noncomputable section

private theorem level_length (n : Nat) (pt : List E) (v : E) :
    RetOK (fun out : PointClaim => out.1.length = n+pt.length) (productLevels n (pt,v)) := by
  induction n generalizing pt v with
  | zero => exact RetOK.ret (by simp)
  | succ n ih =>
    rw [productLevels.eq_def]
    refine (fits_returns (sumcheckFit 3 (by decide) (by decide) v (pt.map some))).bind (fun ⟨x,c⟩ hx => ?_)
    refine RetOK.bind_true fun lo => RetOK.bind_true fun hi =>
      RetOK.bind_true fun _ => RetOK.bind_true fun y => ?_
    refine (ih (y::x) (lo+y*(lo+hi))).mono (fun a ha => ?_)
    simp only [List.length_map] at hx
    simp only [List.length_cons,hx] at ha
    lia

theorem product_lengths (s : Variant) (p : Nat) :
    RetOK (fun out : E × List PointClaim => out.2.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos s).map (· + p))
      (Verifier.Sets.productFrag s p) := by
  delta Verifier.Sets.productFrag
  refine RetOK.bind_true fun _ => RetOK.bind_true fun β => (RetOK.readN 6).bind fun roots hr =>
    RetOK.bind_true fun _ => ?_
  let inputs := (Verifier.Sets.Data.productRhos s).zip roots
  have len : (Verifier.Sets.Data.productRhos s).length ≤ roots.length := by rw [show (Verifier.Sets.Data.productRhos s).length = 6 by cases s <;> rfl,hr]
  refine (mapM_returns (f := fun (rho,v) => productLevels (rho+p) ([],v))
    (fun x : Nat × E => x.1+p) (fun c => c.1.length) (by rintro ⟨u,v⟩; exact level_length (u+p) [] v) inputs).bind (fun cs hc => RetOK.ret ?_)
  change cs.map _ = _
  rw [hc]
  have e := congrArg (List.map (·+p)) (List.map_fst_zip len)
  exact (List.map_map ..).symm.trans e

end
end MldsaGkr.Proof.Protocol.Physical
