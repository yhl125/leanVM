import MldsaGkr.Proof.Protocol.GadgetShapes
import MldsaGkr.Proof.Protocol.Physical.FrontData

namespace MldsaGkr.Proof.Protocol.Physical

variable {β : Type}

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
noncomputable section
open Verifier.Sets (Kind)
open Profiles (Variant)
variable (v : Variant)

def boundaryShape (p : Nat) (f : Kind) (v : InputsMsg) :=
  v.1.point.length = p-4+10+f.extra ∧ v.1.mu.length=16 ∧
    v.2.length = (if f.family = .pw then 1 else 8)

private theorem ret_and {P : VerifierProgram α} {A B : α → Prop}
    (a : RetOK A P) (b : RetOK B P) : RetOK (fun c => A c ∧ B c) P :=
  fun l c h => ⟨a l c h,b l c h⟩

private theorem ret_fold {Q : α → Prop} {f : α → β → VerifierProgram α}
    (hf : ∀ a, Q a → ∀ b, RetOK Q (f a b)) (bs : List β) (a : α) (ha : Q a) :
    RetOK Q (bs.foldlM f a) := by
  induction bs generalizing a with
  | nil => exact RetOK.ret ha
  | cons b bs ih => exact (hf a ha b).bind (fun a' h => ih a' h)

private theorem fixed_mu (width layer c) : RetOK (fun d : GadgetClaim => d.mu.length=16) (fixedLayer width layer c) := by
  delta fixedLayer
  refine RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.bind_true fun _ =>
    RetOK.bind_true fun s => RetOK.bind_true fun (_,_) => RetOK.bind_true fun (_,_) =>
    RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.bind_true fun _ =>
    RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.ret (keccakInstanceWeights_length (keccakLayerPoint s))

private theorem select_mu (p width c) : RetOK (fun d : GadgetClaim => d.mu = c.mu) (selectionLayer p width c) := by
  delta selectionLayer
  exact RetOK.bind_true fun (_,_) => RetOK.ret rfl

private theorem gadget_shape (p : Nat) (lo : 4 ≤ p) (f : Verifier.Family) (layers inputs extra) :
    RetOK (fun v : InputsMsg => v.1.point.length = p-4+10+extra ∧ v.1.mu.length=16 ∧
      v.2.length = if f = .pw then 1 else 8) (gadgetWith p f layers inputs extra) := by
  delta gadgetWith
  refine RetOK.bind_true fun _ => (retOK_sampleN _).bind fun start hs =>
    RetOK.bind_true fun _ => RetOK.bind_true fun _ => ?_
  let Q := fun c : GadgetClaim => c.point.length = p-4+10+extra ∧ c.mu.length=16
  let step := fun (c : GadgetClaim) (x : (List (List Nat × List Nat × List Nat)) × Nat) =>
    let prev := (inputs :: layers.map List.length).getD x.2 0
    if f != .pw && x.2 == 3 then selectionLayer p prev c else fixedLayer prev x.1 c
  refine (ret_fold (Q := Q) (f := step) ?_ layers.zipIdx.reverse _ ?_).bind ?_
  · rintro c hc ⟨l,i⟩
    unfold step
    dsimp only
    split
    · refine (ret_and (fits_returns (selectionFit _ _ _ (by dsimp [Q] at hc; lia))) (select_mu p _ c)).mono ?_
      rintro out ⟨point,mu⟩
      exact ⟨point.trans hc.1,mu ▸ hc.2⟩
    · refine (ret_and (fits_returns (fixedFit _ l c)) (fixed_mu _ l c)).mono ?_
      rintro out ⟨point,mu⟩
      exact ⟨point.trans hc.1,mu⟩
  · constructor
    · simp only [List.length_drop,List.length_take]; lia
    · simp only [eqKernel_length,List.length_take]; rw [Nat.min_eq_left (by lia : 4 ≤ start.length)]; rfl
  · intro c h
    by_cases hf : f = .pw
    · simp only [hf,ite_true]; exact RetOK.ret ⟨h.1,h.2,rfl⟩
    · simp only [hf,ite_false]; exact (RetOK.readN 8).bind fun vs hv => RetOK.bind_true fun _ => RetOK.ret ⟨h.1,h.2,hv⟩

theorem gadget_returns (p : Nat) (lo : 4 ≤ p) (f : Kind) :
    RetOK (boundaryShape p f) (Verifier.Sets.gadgetFrag v p f) := by
  exact gadget_shape p lo f.family (f.layers v) (f.inputs v) f.extra

theorem all_gadget_returns (p : Nat) (lo : 4 ≤ p) (fs : List Kind) :
    RetOK (fun vs => List.Forall₂ (boundaryShape p) fs vs) (familyInputs v p fs) := by
  induction fs with
  | nil => exact RetOK.ret .nil
  | cons f fs ih =>
    unfold familyInputs
    rw [List.mapM_cons]
    exact (gadget_returns v p lo f).bind fun v h => ih.bind fun vs hv => RetOK.ret (.cons h hv)

end
end MldsaGkr.Proof.Protocol.Physical
