import MldsaGkr.Proof.Protocol.FrontData
import MldsaGkr.Proof.Protocol.Physical.FrontGkr
import MldsaGkr.Proof.Protocol.Physical.OpenShapes

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
noncomputable section

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open Verifier.Sets (Subject Candidate Kind)
open Bridge.Sets (position Stack)
variable (P : Params) (hp : Wide P)
def frontData (p : Nat) : VerifierProgram FrontData := do
  let (o,β,cs) ← (do let o ← Verifier.Sets.oodFrag p; let out ← Verifier.Sets.productFrag (variant P hp) p; return (o,out))
  let (os,k) ← rowKeccak P hp p β cs
  let vs ← familyInputs (variant P hp) p families
  return (o,os,k,vs)

def afterFamilies (n : Subject (variant P hp)) {h} (he : n.depth = 4+h) (d : Verifier.Digest)
    (q : Candidate n.toShape) (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg) :=
  (¬keptWire P hp n d q ∨ readWrong P hp n q os ∨ ¬keccakClaims P hp n q k) ∨
    ∃ v ∈ families.zip vs, inputWrong (variant P hp) v.1 (stageStack (variant P hp) n he q) v.2.1 v.2.2

private theorem stage_terminals {n : Subject (variant P hp)} {h} (he : n.depth = 4+h) (q : Candidate n.toShape)
    (bad : tableWrong P hp n q) : ∃ f ∈ families, terminalWrong (variant P hp) f (stageStack (variant P hp) n he q) := by
  have castBad {a b : Nat} (eq : a=b) (g : Stack (2^a)) :
      (¬∀ i, Reduction.Sets.Terminals P (position g i)) →
      ¬∀ i, Reduction.Sets.Terminals (Verifier.Sets.params (variant P hp)) (position (eq ▸ g : Stack (2^b)) i) := by
    cases eq
    rw [params_variant]
    exact id
  obtain ⟨f,hw⟩ := gadget_entry (variant P hp) (stageStack (variant P hp) n he q)
    (castBad he (selectedStack P hp n q) bad)
  exact ⟨f,by delta families Verifier.Sets.families; cases f <;> simp only [List.mem_cons,or_true,true_or],hw⟩

private theorem family_shape (p : Nat) (fs : List Kind) :
    RetOK (fun vs => vs.length = fs.length) (familyInputs (variant P hp) p fs) := by
  induction fs with
  | nil => exact RetOK.ret rfl
  | cons f fs ih =>
    unfold familyInputs
    rw [List.mapM_cons]
    exact RetOK.bind_true fun v => ih.bind fun vs hv => RetOK.ret (by simp [hv])

private theorem row_keccak_shapes (p : Nat) (β : E) (cs : List PointClaim) :
    RetOK (fun (os,k) => openingShape (variant P hp) p os ∧ keccakShape P hp p k) (rowKeccak P hp p β cs) :=
  (row_returns (variant P hp) p β cs).bind fun _os ho => (keccak_returns P hp p).bind fun _k hk => RetOK.ret ⟨ho,hk⟩

/-- The verifier from the first grind to the four gadget targets, on one out-of-domain-selected stack. -/
def savedBy (n : Subject (variant P hp)) (o : StackClaim) (base : List Ev) :=
  ∃ z y, n.point base = some z ∧ n.answer base = some y ∧ o = oodClaim (List.ofFn z) y

def frontDataWith {U} (n : Subject (variant P hp)) {h} (he : n.depth = 4+h) (hd : 4+h ≤ 23) (d : Verifier.Digest)
    {entry : List Ev → Prop} (O : OodStep P hp U n d entry) :
    Spec (frontData P hp n.depth) entry
      (fun (o,os,k,vs) hist => openingShape (variant P hp) n.depth os ∧ keccakShape P hp n.depth k ∧ vs.length = 4 ∧
        ∃ base, base <+: hist ∧ savedBy P hp n o base ∧ selectedDoom n d base
          (fun q => afterFamilies P hp n he d q os k vs))
      εmsg U (linearLead (variant P hp) n.depth) := by
  have size : n.depth ≤ 23 := by lia
  let R := fun (v : StackClaim × E × List PointClaim) =>
    v.2.2.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos (variant P hp)).map (·+n.depth)
  have ret : RetOK R (do let o ← Verifier.Sets.oodFrag n.depth; let out ← Verifier.Sets.productFrag (variant P hp) n.depth; return (o,out)) :=
    RetOK.bind_true fun o => (product_lengths (variant P hp) n.depth).bind fun out hs => RetOK.ret hs
  unfold frontData
  apply (withReturn (oodProductWith P hp n size d O) ret).bind'
  rintro ⟨o,β,cs⟩
  by_cases shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos (variant P hp)).map (·+n.depth)
  · let F := fun (base : List Ev) => fun q => afterProducts P hp n d q ∨
      ∃ v ∈ ProductDescent.tables.zip cs, leafWrong P (selectedStack P hp n q) β v
    let track := fun (base hist : List Ev) => base <+: hist ∧ savedBy P hp n o base
    have stable (base : List Ev) : ∀ h l, track base h → track base (h++l) :=
      fun hist l ht => ⟨ht.1.trans (List.prefix_append ..),ht.2⟩
    let head := fun base => (withReturn (rowKeccakSpec P hp n (familyHead (variant P hp) n.depth h families)
      (le_trans le_add_self (familyHead_le (variant P hp) he hd families)) size d base β cs shape)
      (row_keccak_shapes P hp n.depth β cs)).frame (track base) (stable base)
    let remainingClaims := fun (base : List Ev) (out : List RowOpening × KeccakResult) =>
      fun q => tableWrong P hp n q ∨ ¬keptWire P hp n d q ∨ readWrong P hp n q out.1 ∨ ¬keccakClaims P hp n q out.2
    let mid := fun (out : List RowOpening × KeccakResult) hist => openingShape (variant P hp) n.depth out.1 ∧
      keccakShape P hp n.depth out.2 ∧ ∃ base, track base hist ∧ selectedDoom n d base (remainingClaims base out)
    apply ((Spec.exPre (fun base => (head base).mono (fun _ h => h)
      (fun out hist h => (show mid out hist from ⟨h.2.1.1,h.2.1.2,base,h.1,h.2.2⟩))
      le_rfl le_rfl le_rfl)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
    · rintro ⟨os,k⟩
      let keep := fun q => ¬keptWire P hp n d q ∨ readWrong P hp n q os ∨ ¬keccakClaims P hp n q k
      let tail := fun base => (withReturn (familyInputsSpec (variant P hp) n he hd d base families keep)
        (family_shape P hp n.depth families)).frame (fun hist => track base hist ∧
          openingShape (variant P hp) n.depth os ∧ keccakShape P hp n.depth k) (fun _ _ h => ⟨stable _ _ _ h.1,h.2⟩)
      let post := fun (vs : List InputsMsg) hist => openingShape (variant P hp) n.depth os ∧ keccakShape P hp n.depth k ∧
        vs.length=4 ∧ ∃ base, base <+: hist ∧ savedBy P hp n o base ∧
          selectedDoom n d base (fun q => afterFamilies P hp n he d q os k vs)
      apply ((Spec.exPre (fun base => (tail base).mono (fun _ h => h)
        (fun vs hist h => (show post vs hist from ⟨h.1.2.1,h.1.2.2,h.2.1,base,h.1.1.1,h.1.1.2,h.2.2⟩))
        le_rfl le_rfl le_rfl)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
      · intro vs
        exact (Spec.ret (o,os,k,vs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
      · rintro hist ⟨ho,hk,base,hb,hd⟩
        refine ⟨base,⟨hb,ho,hk⟩,selected_map (fun q h => ?_) hd⟩
        rcases h with wrong|other
        · exact Or.inr (stage_terminals P hp he q wrong)
        · exact Or.inl other
    · rintro hist ⟨_,base,hb,hs,ho,hd⟩
      exact ⟨base,⟨hb,ho⟩,hs,hd⟩
  · exact Spec.dead.mono (fun _ h => shape h.1) (fun _ _ h => h) le_rfl zero_le le_rfl

end
end MldsaGkr.Proof.Protocol.Physical
