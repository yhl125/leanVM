import MldsaGkr.Verifier.ShapeGkr
import MldsaGkr.Proof.Protocol.RowTarget
namespace MldsaGkr.Proof.Protocol

variable {β : Type}

variable {α : Type}
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Verifier VerifierProgram
open MldsaGkr.Reduction
noncomputable section

theorem fits_returns {P : VerifierProgram α} {s Q} (H : Fits Q s P) : RetOK Q P := by
  intro l a ha
  obtain ⟨_,_,hf⟩ := H.history ha
  cases hf
  assumption

theorem mapM_returns {f : α → VerifierProgram β} (a : α → Nat) (b : β → Nat)
    (hf : ∀ x, RetOK (fun y => b y = a x) (f x)) (xs : List α) :
    RetOK (fun ys => ys.map b = xs.map a) (xs.mapM f) := by
  induction xs with
  | nil => exact RetOK.ret rfl
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (hf x).bind fun y hy => ih.bind fun ys hys => RetOK.ret (by simp [hy,hys])

private theorem level_length (n : Nat) (pt : List E) (v : E) :
    RetOK (fun out : PointClaim => out.1.length = n+pt.length) (productLevels n (pt,v)) := by
  induction n generalizing pt v with
  | zero => exact RetOK.ret (by simp)
  | succ n ih =>
    unfold productLevels
    refine (fits_returns (sumcheckFit 3 (by decide) (by decide) v (pt.map some))).bind (fun ⟨x,c⟩ hx => ?_)
    refine RetOK.bind_true fun lo => RetOK.bind_true fun hi =>
      RetOK.bind_true fun _ => RetOK.bind_true fun y => ?_
    refine (ih (y::x) (lo+y*(lo+hi))).mono (fun a ha => ?_)
    simp only [List.length_map] at hx
    simp only [List.length_cons,hx] at ha
    lia

theorem product_lengths (p : Nat) :
    RetOK (fun out : E × List PointClaim => out.2.map (fun c => c.1.length) = Data.productRhos.map (· + p))
      (productFrag p) := by
  unfold productFrag
  refine RetOK.bind_true fun _ => RetOK.bind_true fun β => (RetOK.readN 6).bind fun roots hr =>
    RetOK.bind_true fun _ => ?_
  let inputs := Data.productRhos.zip roots
  have len : Data.productRhos.length ≤ roots.length := by rw [show Data.productRhos.length = 6 by decide,hr]
  refine (mapM_returns (f := fun (rho,v) => productLevels (rho+p) ([],v))
    (fun x : Nat × E => x.1+p) (fun c => c.1.length) (by rintro ⟨u,v⟩; exact level_length (u+p) [] v) inputs).bind (fun cs hc => RetOK.ret ?_)
  change cs.map _ = _
  rw [hc]
  have e := congrArg (List.map (·+p)) (List.map_fst_zip len)
  exact (List.map_map ..).symm.trans e

end
end MldsaGkr.Proof.Protocol

