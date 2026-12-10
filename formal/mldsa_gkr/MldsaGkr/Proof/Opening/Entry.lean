import MldsaGkr.Proof.Opening.Claims

namespace MldsaGkr.Proof.Opening

open MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)

private theorem oodForm (p : Nat) :
    RetOK (fun c => ∃ z y, c = oodClaim z y) (oodFrag p) := by
  rw [oodFrag, Front.readOod_eq]
  exact RetOK.bind_true fun _ => RetOK.bind_true fun z => RetOK.bind_true fun y =>
    RetOK.ret ⟨z, y, rfl⟩

private theorem ringForm (r s : List E) :
    RetOK (fun a : RingResult => ∃ cs, a.2 = fun x => ringWeight r x cs) (ringSwitch r s) := by
  unfold ringSwitch
  exact RetOK.bind_true fun _ => RetOK.bind_true fun _ => RetOK.ret ⟨_, rfl⟩

theorem reduced_claims (n p : Nat) (d : Verifier.Digest) :
    RetOK (fun cs : List StackClaim => cs.length = 3 ∧ ∀ c ∈ cs, IsMultiaffine (16+p) c.1)
      (reducedClaims n p d) := by
  unfold reducedClaims
  refine (oodForm p).bind fun c hc => ?_
  obtain ⟨z, y, rfl⟩ := hc
  refine RetOK.bind_true fun (β, leaves) => RetOK.bind_true fun opens => RetOK.bind_true fun k =>
    RetOK.bind_true fun b8 => RetOK.bind_true fun b4 => RetOK.bind_true fun b1 =>
    RetOK.bind_true fun pw => RetOK.bind_true fun (r, s) => ?_
  exact (ringForm r s).bind fun a ⟨ca, ha⟩ => (ringForm k.point k.slices).bind fun b ⟨cb, hb⟩ =>
    RetOK.ret ⟨rfl, inner_claims_multiaffine a b r ca k.point cb z y ha hb⟩

end MldsaGkr.Proof.Opening
