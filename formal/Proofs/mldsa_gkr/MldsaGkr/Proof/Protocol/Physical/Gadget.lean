import MldsaGkr.Proof.Protocol.Gadget
import MldsaGkr.Proof.Protocol.Physical.NativeLayers
import MldsaGkr.Proof.Protocol.Physical.FamilyCore
import MldsaGkr.Proof.Protocol.Physical.Product

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
noncomputable section
set_option maxRecDepth 10000

open Verifier.Sets (Kind Candidate)
open Profiles (Variant)
variable (v : Variant)

private def targetsSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (p : Nat) (f : Verifier.Family) (c : GadgetClaim) (P : Prop) :
    Spec (readTargets p f c) (fun _ => P) (fun (out,vs) _ =>
      out = c ∧ P ∧ targetsPass p f c vs) εmsg (targetLead f T) T := by
  unfold readTargets targetsPass
  by_cases hf : f = .pw
  · simp only [targetLead,hf,ite_true,pure_eq]
    exact (Spec.ret _).mono (fun _ h => ⟨rfl,h,rfl⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl
  · simp only [targetLead,hf,ite_false]
    apply (readNSuccSpec (fun _ => P) (fun _ _ h => h) hT 7).bind'
    intro vs
    apply (Spec.require (Post := fun _ _ => P ∧ vs.length = 8 ∧
      dot (eqKernel ((c.point.drop (p-4+7)).take 3)) vs = c.value)
      (fun _ h hp => ⟨h.2,h.1,hp⟩)).bind'
    intro _
    exact (Spec.ret _).mono (fun _ h => ⟨rfl,h⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl

private theorem frag_core (h : Nat) (f : Kind) :
    Verifier.Sets.gadgetFrag v (4+h) f = (familyCore v (h := h) f).bind (readTargets (4+h) f.family) := by
  delta Verifier.Sets.gadgetFrag
  unfold gadgetWith familyCore
  simp only [Family.stage_width,layerLog,VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq]
  have dim : 4+h+10+f.extra = 4+High h f.extra := by unfold High; lia
  rw [dim]
  change _ = (grindProofOfWork _).bind _
  apply congrArg (grindProofOfWork _ |>.bind ·)
  funext _
  apply congrArg (sampleChallenges _ |>.bind ·)
  funext xs
  apply congrArg (readScalar.bind ·)
  funext y
  apply congrArg ((require _).bind ·)
  funext _
  rw [←step_eq_native,Family.native_layers]
  rfl

/-- The actual family fragment returns one physical input claim for Pointwise or the checked eight stage targets for BF. -/
def fixedGadgetSpecAll (T : ℝ≥0∞) (hT : rawError 2 + T ≤ εmsg) {h : Nat} (hp : 4+h ≤ 23) (f : Kind)
    (g : MldsaGkr.Bridge.Sets.Stack (2^(4+h))) (carry : Prop) :
    let B := Family.inputs v g f
    let a := table (E := E) ((Family.net v f).eval B)
    Spec (Verifier.Sets.gadgetFrag v (4+h) f) (fun _ => carry ∨ ∃ b j, a b j ≠ prescribed (Family.live f) b j)
      (fun (out,vs) _ => ∃ next : Claim E (High h f.extra) (f.inputs v),
        out = wireClaim next ∧ targetsPass (4+h) f.family out vs ∧
        (carry ∨ next.value ≠ next.trueValue B)) εmsg (familyLead h f) T := by
  rw [frag_core]
  apply (familyCoreSpecAll v (targetLead f.family T)
    ((add_le_add le_rfl (targetLead_le _ T)).trans hT) f hp g carry).bind'
  intro out
  apply (targetsSpec T (le_trans le_add_self hT) _ _ _ _).mono (fun _ h => h) _ le_rfl le_rfl le_rfl
  rintro ⟨c,vs⟩ _ ⟨rfl,⟨next,he,hw⟩,hs⟩
  exact ⟨next,he,hs,hw⟩

def stageStack (n : Verifier.Sets.Subject v) {h : Nat} (he : n.depth = 4+h) (q : Candidate n.toHeaderShape.toShape) :
    MldsaGkr.Bridge.Sets.Stack (2^(4+h)) := he ▸ Verifier.Sets.stack n.toHeaderShape.toShape q

def terminalWrong {h : Nat} (f : Kind) (g : MldsaGkr.Bridge.Sets.Stack (2^(4+h))) :=
  ∃ b j, table (E := E) ((Family.net v f).eval (Family.inputs v g f)) b j ≠ prescribed (Family.live f) b j

def inputWrong {h : Nat} (f : Kind) (g : MldsaGkr.Bridge.Sets.Stack (2^(4+h)))
    (out : GadgetClaim) (vs : List E) :=
  ∃ next : Claim E (High h f.extra) (f.inputs v),
    out = wireClaim next ∧ targetsPass (4+h) f.family out vs ∧ next.value ≠ next.trueValue (Family.inputs v g f)

/-- For any of the three butterfly groups or Pointwise, the selected candidate is fixed throughout the reduction. -/
def gadgetSpec (T : ℝ≥0∞) (hT : rawError 2 + T ≤ εmsg) (n : Verifier.Sets.Subject v) {h : Nat} (he : n.depth = 4+h) (hp : 4+h ≤ 23)
    (d : Verifier.Digest) (base : List Ev) (f : Kind) (pending : Candidate n.toHeaderShape.toShape → Prop) :
    Spec (Verifier.Sets.gadgetFrag v n.depth f)
      (fun _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ terminalWrong v f (stageStack v n he q)))
      (fun (out,vs) _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ inputWrong v f (stageStack v n he q) out vs)) εmsg (familyLead h f) T := by
  apply Spec.congr (congrArg (fun p => Verifier.Sets.gadgetFrag v p f) he.symm)
  cases sel : n.winner base with
  | none =>
    apply ((fixedGadgetSpecAll v T hT hp f (fun _ => 0) True).frame (fun _ => n.separated base)
      (fun _ _ hs => hs)).mono (fun _ hs => ⟨hs.1,Or.inl trivial⟩)
      (fun _ _ hs => ⟨hs.1,Or.inr (fun _ eq => by contradiction)⟩) le_rfl le_rfl le_rfl
  | some q =>
    apply ((fixedGadgetSpecAll v T hT hp f (stageStack v n he q) (n.good d base ∨ pending q)).frame
      (fun _ => n.separated base) (fun _ _ hs => hs)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨hs,hg|rest⟩
      · exact ⟨hs,Or.inl (Or.inl hg)⟩
      · exact ⟨hs,(rest q rfl).imp_left Or.inr⟩
    · rintro ⟨out,vs⟩ _ ⟨hs,next,hw,check,(hg|rem)|wrong⟩
      · exact ⟨hs,Or.inl hg⟩
      · exact ⟨hs,Or.inr fun _ eq => by cases eq; exact Or.inl rem⟩
      · exact ⟨hs,Or.inr fun _ eq => by cases eq; exact Or.inr ⟨next,hw,check,wrong⟩⟩


theorem gadget_entry {h : Nat} (g : Bridge.Sets.Stack (2^(4+h)))
    (bad : ¬∀ i, Reduction.Sets.Terminals (Verifier.Sets.params v) (Bridge.Sets.position g i)) :
    ∃ f, terminalWrong v f g := by
  by_contra! all
  have eq (f : Kind) (b j) :
      table (E := E) ((Family.net v f).eval (Family.inputs v g f)) b j = prescribed (Family.live f) b j :=
    Classical.not_not.mp (fun hn => all f ⟨b,j,hn⟩)
  exact bad (Family.all_good v g eq)

end
end MldsaGkr.Proof.Protocol.Physical
