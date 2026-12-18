import MldsaGkr.Proof.Protocol.NativeLayers
import MldsaGkr.Proof.Protocol.FamilyCore
import MldsaGkr.Proof.Protocol.Product

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
noncomputable section
set_option maxRecDepth 10000

def readTargets (p : Nat) (f : Verifier.Family) (c : GadgetClaim) :
    VerifierProgram (GadgetClaim × List E) := do
  if f = .pw then return (c,[c.value])
  let targets ← readScalars 8
  require (dot (eqKernel ((c.point.drop (p-4+7)).take 3)) targets = c.value)
  return (c,targets)

def targetsPass (p : Nat) (f : Verifier.Family) (c : GadgetClaim) (vs : List E) :=
  if f = .pw then vs = [c.value]
  else vs.length = 8 ∧ dot (eqKernel ((c.point.drop (p-4+7)).take 3)) vs = c.value

def targetLead (f : Verifier.Family) (T : ℝ≥0∞) := if f = .pw then T else 0

theorem targetLead_le (f : Verifier.Family) (T : ℝ≥0∞) : targetLead f T ≤ T := by
  unfold targetLead; split <;> simp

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

private theorem frag_core (h : Nat) (f : TerminalDraw.Family) :
    gadgetFrag (4+h) (stage f) = (familyCore (h := h) f).bind (readTargets (4+h) (stage f)) := by
  have hh : gadgetFrag (4+h) (stage f) = gadgetWith (4+h) (stage f)
      (stageLayers f) (inputWidth f) (memberBits f) := by cases f <;> rfl
  rw [hh]
  unfold gadgetWith familyCore
  simp only [stage_width,layerLog,VerifierProgram.bind_eq,VerifierProgram.bind_assoc,VerifierProgram.pure_eq]
  have dim : 4+h+10+memberBits f = 4+High h (memberBits f) := by unfold High; lia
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
  rw [←step_eq_native,native_layers]
  rfl

/-- The actual family fragment returns one physical input claim for Pointwise or the checked eight stage targets for BF. -/
def fixedGadgetSpecAll (T : ℝ≥0∞) (hT : rawError 2 + T ≤ εmsg) {h : Nat} (hp : 4+h ≤ 53) (f : TerminalDraw.Family)
    (g : MldsaGkr.Bridge.Records.Stack (2^(4+h))) (carry : Prop) :
    let B := inputs g f
    let a := table (E := E) ((net f).eval B)
    Spec (gadgetFrag (4+h) (stage f)) (fun _ => carry ∨ ∃ b j, a b j ≠ prescribed f.live b j)
      (fun (out,vs) _ => ∃ next : Claim E (High h (memberBits f)) (inputWidth f),
        out = wireClaim next ∧ targetsPass (4+h) (stage f) out vs ∧
        (carry ∨ next.value ≠ next.trueValue B)) εmsg (familyLead h f) T := by
  rw [frag_core]
  apply (familyCoreSpecAll (targetLead (stage f) T)
    ((add_le_add le_rfl (targetLead_le _ T)).trans hT) f hp g carry).bind'
  intro out
  apply (targetsSpec T (le_trans le_add_self hT) _ _ _ _).mono (fun _ h => h) _ le_rfl le_rfl le_rfl
  rintro ⟨c,vs⟩ _ ⟨rfl,⟨next,he,hw⟩,hs⟩
  exact ⟨next,he,hs,hw⟩

def stageStack (n : Verifier.Subject) {h : Nat} (he : n.depth = 4+h) (q : Keccak.Candidate n) :
    MldsaGkr.Bridge.Records.Stack (2^(4+h)) := he ▸ selectedStack n q

def terminalWrong {h : Nat} (f : TerminalDraw.Family) (g : MldsaGkr.Bridge.Records.Stack (2^(4+h))) :=
  ∃ b j, table (E := E) ((net f).eval (inputs g f)) b j ≠ prescribed f.live b j

def inputWrong {h : Nat} (f : TerminalDraw.Family) (g : MldsaGkr.Bridge.Records.Stack (2^(4+h)))
    (out : GadgetClaim) (vs : List E) :=
  ∃ next : Claim E (High h (memberBits f)) (inputWidth f),
    out = wireClaim next ∧ targetsPass (4+h) (stage f) out vs ∧ next.value ≠ next.trueValue (inputs g f)

/-- For any of EightButterflies, FourButterflies, SingleButterfly and Pointwise, the selected candidate is fixed throughout the reduction. -/
def gadgetSpec (T : ℝ≥0∞) (hT : rawError 2 + T ≤ εmsg) (n : Verifier.Subject) {h : Nat} (he : n.depth = 4+h) (hp : 4+h ≤ 53)
    (d : Verifier.Digest) (base : List Ev) (f : TerminalDraw.Family) (pending : Keccak.Candidate n → Prop) :
    Spec (gadgetFrag n.depth (stage f))
      (fun _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ terminalWrong f (stageStack n he q)))
      (fun (out,vs) _ => n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q →
        pending q ∨ inputWrong f (stageStack n he q) out vs)) εmsg (familyLead h f) T := by
  apply Spec.congr (congrArg (fun p => gadgetFrag p (stage f)) he.symm)
  cases sel : n.winner base with
  | none =>
    apply ((fixedGadgetSpecAll T hT hp f (fun _ => 0) True).frame (fun _ => n.separated base)
      (fun _ _ hs => hs)).mono (fun _ hs => ⟨hs.1,Or.inl trivial⟩)
      (fun _ _ hs => ⟨hs.1,Or.inr (fun _ eq => by contradiction)⟩) le_rfl le_rfl le_rfl
  | some q =>
    apply ((fixedGadgetSpecAll T hT hp f (stageStack n he q) (n.good d base ∨ pending q)).frame
      (fun _ => n.separated base) (fun _ _ hs => hs)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨hs,hg|rest⟩
      · exact ⟨hs,Or.inl (Or.inl hg)⟩
      · exact ⟨hs,(rest q rfl).imp_left Or.inr⟩
    · rintro ⟨out,vs⟩ _ ⟨hs,next,hw,check,(hg|rem)|wrong⟩
      · exact ⟨hs,Or.inl hg⟩
      · exact ⟨hs,Or.inr fun _ eq => by cases eq; exact Or.inl rem⟩
      · exact ⟨hs,Or.inr fun _ eq => by cases eq; exact Or.inr ⟨next,hw,check,wrong⟩⟩

local macro "physicalTerminals" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.GadgetLayer.Family `MldsaGkr.Reduction.GadgetLayer.all_good))

/-- A failed BF or Pointwise field provides a concrete family to which gadgetSpec applies. -/
theorem gadget_entry {h : Nat} (g : MldsaGkr.Bridge.Records.Stack (2^(4+h)))
    (bad : ¬MldsaGkr.Bridge.InnerRelation.BFTables g ∨ ¬MldsaGkr.Bridge.InnerRelation.PWTable g) :
    ∃ f, terminalWrong f g := by
  by_contra! all
  have eq (f : TerminalDraw.Family) (b j) :
      table (E := E) ((net f).eval (inputs g f)) b j = prescribed f.live b j :=
    Classical.not_not.mp (fun hn => all f ⟨b,j,hn⟩)
  obtain ⟨bf,pw⟩ := physicalTerminals g eq
  exact bad.elim (· bf) (· pw)

end
end MldsaGkr.Proof.Protocol
