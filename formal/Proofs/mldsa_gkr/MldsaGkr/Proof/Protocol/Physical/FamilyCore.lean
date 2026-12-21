import MldsaGkr.Proof.Protocol.FamilyCore
import MldsaGkr.Proof.Protocol.Physical.GadgetInitial
import MldsaGkr.Proof.Protocol.Physical.LayerChain
import MldsaGkr.Proof.Protocol.Physical.FamilyRows

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal
noncomputable section
set_option maxRecDepth 8192

open Verifier.Sets (Kind)
open Profiles (Variant)
variable (v : Variant)

def familyCore {h : Nat} (f : Kind) : VerifierProgram GadgetClaim := do
  let k := 4+High h f.extra
  let total := k+Nat.clog 2 (Family.live f)
  grindProofOfWork (grindingBits total)
  let xs ← sampleChallenges total
  let c := nativeInitial k (Family.live f) xs
  let y ← readScalar
  require (y = c.value)
  (layerCode (Family.net v f)).foldlM (layerStep (4+h)) c

def familyLead (h : Nat) (f : Kind) :=
  rawError (4+High h f.extra + Nat.clog 2 (Family.live f))

theorem familyLead_le {h} (hp : 4+h ≤ 23) (f : Kind) :
    rawError 2 + familyLead h f ≤ εmsg := by
  rw [familyLead,raw_add]
  apply raw_le
  delta Kind.extra
  cases f <;> simp only [Family.live, High,
    show Nat.clog 2 74 = 7 by decide, show Nat.clog 2 51 = 6 by decide] <;> omega

theorem family_ends (f : Kind) : endsFixed (Family.net v f) := by
  cases v <;> cases f <;> first | exact True.intro | exact ⟨by intro h; contradiction, True.intro⟩

theorem family_nonempty (f : Kind) : layerCode (Family.net v f) ≠ [] := by
  cases v <;> cases f <;> intro h <;> contradiction

def familyCoreSpecAll (T : ℝ≥0∞) (hT : rawError 2 + T ≤ εmsg) {h : Nat} (f : Kind) (hp : 4+h ≤ 23)
    (g : MldsaGkr.Bridge.Sets.Stack (2^(4+h))) (carry : Prop) :
    let B := Family.inputs v g f
    let a := table (E := E) ((Family.net v f).eval B)
    Spec (familyCore v (h := h) f)
      (fun _ => carry ∨ ∃ b j, a b j ≠ prescribed (Family.live f) b j)
      (fun out _ => ∃ next : Claim E (High h f.extra) (f.inputs v), out = wireClaim next ∧
        (carry ∨ next.value ≠ next.trueValue B)) εmsg (familyLead h f) T := by
  let B := Family.inputs v g f
  let a := table (E := E) ((Family.net v f).eval B)
  let k := 4+High h f.extra
  let bits := k + Nat.clog 2 (Family.live f)
  unfold familyCore
  simp only [grindingBits,grindProofOfWork,ite_true,VerifierProgram.ret_bind,VerifierProgram.bind_eq]
  apply (gadgetStartSpecAll f hp carry a).bind'
  intro xs
  by_cases len : xs.length = bits
  · let r := fun i : Fin bits => xs.getD i.val 0
    let init := GadgetLayer.initial r (publicValue (k := k) (t := Nat.clog 2 (Family.live f)) (Family.live f) r)
    have input : nativeInitial k (Family.live f) xs = wireClaim init := by
      have e : List.ofFn r = xs := ofFn_getD len
      exact (congrArg (nativeInitial k (Family.live f)) e.symm).trans (native_initial r)
    let W := carry ∨ init.value ≠ init.trueValue ((Family.net v f).eval B)
    apply (Spec.readE (Post := fun _ _ => W) (T := 0) (fun _ _ h0 =>
      h0.2.imp_right (fun ne eq => ne ((initial_eval ((Family.net v f).eval B) r init.value).trans eq.symm))) zero_le).bind'
    intro y
    rw [input]
    apply (Spec.require (Post := fun _ _ => W) (fun _ hw _ => hw)).bind'
    intro _
    have hl : nextLead (layerCode (Family.net v f)).length T = 0 := by simp [nextLead, family_nonempty]
    exact (Shared.layerChainSpec T hT (p:=4+h) (by lia) (Family.net v f) (family_ends v f) B init carry).mono
      (fun _ h => h) (fun _ _ h => h) le_rfl (le_of_eq hl) le_rfl
  · exact Spec.dead.mono (fun _ h => len h.1) (fun _ _ h => h) le_rfl zero_le le_rfl

end
end MldsaGkr.Proof.Protocol.Physical
