import MldsaGkr.Proof.Protocol.Coverage
import MldsaGkr.Proof.Protocol.Physical.LinearConsistency

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal
noncomputable section
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open Verifier.Sets (Subject laneHeight OodSeparation)
variable (P : Params) (hp : Wide P)
set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def toRingA (n p : Nat) (d : Verifier.Digest) : VerifierProgram SliceData := do
  let (o,os,k,vs) ← frontData P hp p
  let (r,s) ← Verifier.Sets.lincheckFrag (variant P hp) n p d os k vs
  return (o,r,s,k.point,k.slices)

def sliceStateOf (n : Subject (variant P hp)) (d : Verifier.Digest) (v : SliceData) (hist : List Ev) :=
  let (o,ra,sa,rb,sb) := v
  ra.length=17+n.depth ∧ sa.length=64 ∧ rb.length=laneHeight (variant P hp) n.depth+6 ∧ sb.length=64 ∧
    ∃ base, base <+: hist ∧ savedBy P hp n o base ∧ n.separated base ∧
      (n.good d base ∨ finalDoom P hp n base ra rb (sliceMsg sa) (sliceMsg sb))

private theorem data_shapes (p : Nat) (lo : 4 ≤ p) :
    RetOK (fun (v : FrontData) => List.Forall₂ (boundaryShape p) families v.2.2.2) (frontData P hp p) :=
  RetOK.bind_true fun (_,_,_) => RetOK.bind_true fun (_,_) =>
    (all_gadget_returns (variant P hp) p lo families).bind fun _ h => RetOK.ret h

/-- From the first out-of-domain draw to the last linear consistency read, the physical obligations on the same
    selected column reduce to the two slice families and the saved out-of-domain equality. -/
def coverageWith {U} (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Subject (variant P hp)) {h} (he : n.depth=4+h) (hd : 4+h ≤ 23) (d : Verifier.Digest)
    {entry : List Ev → Prop} (O : OodStep P hp U n d entry) :
    Spec (toRingA P hp n.val n.depth d) entry (sliceStateOf P hp n d) εmsg U T := by
  have size : n.depth ≤ 23 := by lia
  unfold toRingA
  apply (withReturn (frontDataWith P hp n he hd d O) (data_shapes P hp n.depth (by lia))).bind'
  rintro ⟨o,os,k,vs⟩
  by_cases shapes : openingShape (variant P hp) n.depth os ∧ keccakShape P hp n.depth k ∧
      List.Forall₂ (boundaryShape n.depth) families vs
  · obtain ⟨ho,hk,hv⟩ := shapes
    let track := fun (base hist : List Ev) => base <+: hist ∧ savedBy P hp n o base
    let out := fun (rs : List E × List E) hist => sliceStateOf P hp n d (o,rs.1,rs.2,k.point,k.slices) hist
    let S := fun base => ((lincheckSpec P hp T hT n he size d base os k vs ho hk hv).frame (track base)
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

/-- Every accepted count has the required shape and both preflight bounds. -/
def fixedCoverage (L n : Nat) (ok : Verifier.Sets.validCount (variant P hp) n) (d : Verifier.Digest)
    (O : OodSeparation (variant P hp) L n d) (T : ℝ≥0∞) (hT : T ≤ εmsg) :
    Spec (toRingA P hp n (depth n) d) (fun _ => True)
      (sliceStateOf P hp (Verifier.Sets.subject (variant P hp) n ok) d)
      εmsg (oodError L (17+depth n)) T := by
  have lo := depth_ge n
  have cap := ((Verifier.Sets.native_preflight (variant P hp) n).mp ok).2.1
  exact coverageWith P hp T hT (Verifier.Sets.subject (variant P hp) n ok) (h:=depth n-4)
    (show depth n = 4+(depth n-4) by omega) (by omega) d (fixedOodStep P hp L n ok d O)

end
end MldsaGkr.Proof.Protocol.Physical
