import MldsaGkr.Proof.Opening.Sets.Claims

namespace MldsaGkr.Proof.Opening.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)
open MldsaGkr.Verifier (RingResult)
open Verifier.Sets
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)

private theorem oodForm (d : Nat) :
    RetOK (fun c => ∃ z y, c = oodClaim z y) (oodFrag d) := by
  delta oodFrag
  rw [Front.readOod_eq]
  exact RetOK.bind_true fun z => RetOK.bind_true fun y => RetOK.ret ⟨z,y,rfl⟩

private theorem ringForm (r s : List E) :
    RetOK (fun a : RingResult => ∃ cs, a.2 = fun x => ringWeight r x cs) (ringSwitch r s) := by
  delta ringSwitch
  exact RetOK.bind_true fun _ => RetOK.ret ⟨_,rfl⟩

theorem reduced_claims (p : Params) (hp : Wide p) (n d : Nat) (digest : Verifier.Digest) :
    RetOK (fun cs : List StackClaim => cs.length = 3 ∧ ∀ c ∈ cs, IsMultiaffine (17+d) c.1)
      (reducedClaims (variant p hp) n d digest) := by
  delta reducedClaims
  refine (oodForm d).bind fun c hc => ?_
  obtain ⟨z,y,rfl⟩ := hc
  refine RetOK.bind_true fun (_,_) => RetOK.bind_true fun _ => RetOK.bind_true fun k =>
    RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.bind_true fun _ =>
    RetOK.bind_true fun _ => RetOK.bind_true fun (r,s) => ?_
  exact (ringForm r s).bind fun a ⟨ca,ha⟩ => (ringForm k.point k.slices).bind fun b ⟨cb,hb⟩ =>
    RetOK.ret ⟨rfl, inner_claims_multiaffine p hp a b r ca k.point cb z y ha hb⟩

end MldsaGkr.Proof.Opening.Sets
