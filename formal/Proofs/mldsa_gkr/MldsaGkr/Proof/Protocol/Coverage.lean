import MldsaGkr.Proof.Protocol.LinearConsistency
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

abbrev SliceData := StackClaim × List E × List E × List E × List E
def toRingA (n p : Nat) (d : Verifier.Digest) : VerifierProgram SliceData := do
  let (o,os,k,vs) ← frontData p
  let (r,s) ← lincheckFrag n p d os k vs
  return (o,r,s,k.point,k.slices)

def sliceStateOf (n : Verifier.Subject) (d : Verifier.Digest) (v : SliceData) (hist : List Ev) :=
  let (o,ra,sa,rb,sb) := v
  ra.length=16+n.depth ∧ sa.length=64 ∧ rb.length=n.depth+13 ∧ sb.length=64 ∧
    ∃ base, base <+: hist ∧ savedBy n o base ∧ n.separated base ∧
      (n.good d base ∨ finalDoom n base ra rb (sliceMsg sa) (sliceMsg sb))

private theorem data_shapes (p : Nat) (lo : 4 ≤ p) :
    RetOK (fun (v : FrontData) => List.Forall₂ (boundaryShape p) families v.2.2.2) (frontData p) :=
  RetOK.bind_true fun (_,_,_) => RetOK.bind_true fun (_,_) =>
    (all_gadget_returns p lo families).bind fun _ h => RetOK.ret h

/-- From the first out-of-domain draw to the last linear consistency read, all eight Good obligations on the same
    selected column reduce to the two slice families and the saved out-of-domain equality. -/
def coverageWith {U} (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Verifier.Subject) {h} (he : n.depth=4+h) (hp : 4+h ≤ 53) (d : Verifier.Digest)
    {entry : List Ev → Prop} (O : OodStep U n d entry) :
    Spec (toRingA n.val n.depth d) entry (sliceStateOf n d) εmsg U T := by
  have size : n.depth ≤ 53 := by lia
  unfold toRingA
  apply (withReturn (frontDataWith n he hp d O) (data_shapes n.depth (by lia))).bind'
  rintro ⟨o,os,k,vs⟩
  by_cases shapes : openingShape n.depth os ∧ keccakShape n.depth k ∧
      List.Forall₂ (boundaryShape n.depth) families vs
  · obtain ⟨ho,hk,hv⟩ := shapes
    let track := fun (base hist : List Ev) => base <+: hist ∧ savedBy n o base
    let out := fun (rs : List E × List E) hist => sliceStateOf n d (o,rs.1,rs.2,k.point,k.slices) hist
    let S := fun base => ((lincheckSpec T hT n he size d base os k vs ho hk hv).frame (track base)
      (fun _ _ hh => ⟨hh.1.trans (List.prefix_append ..),hh.2⟩)).mono
      (fun _ hh => hh) (fun rs hist hh => (show out rs hist from
        ⟨hh.2.1,hh.2.2.1,hk.2.1,hk.2.2,base,hh.1.1,hh.1.2,hh.2.2.2⟩)) le_rfl le_rfl le_rfl
    apply ((Spec.exPre S).mono _ (fun _ _ hh => hh) le_rfl le_rfl le_rfl).bind'
    · rintro ⟨r,s⟩
      exact (Spec.ret _).mono (fun _ hh => hh) (fun _ _ hh => hh) le_rfl le_rfl le_rfl
    · rintro hist ⟨_,_,_,_,base,pref,save,dd⟩
      exact ⟨base,⟨pref,save⟩,dd⟩
  · apply Spec.dead.mono _ (fun _ _ hh => hh) le_rfl zero_le le_rfl
    rintro hist ⟨hv,ho,hk,_⟩
    exact shapes ⟨ho,hk,hv⟩

end
end MldsaGkr.Proof.Protocol
