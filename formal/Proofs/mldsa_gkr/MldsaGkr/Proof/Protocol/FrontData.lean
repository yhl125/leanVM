import MldsaGkr.Proof.Protocol.OpenShapes
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
noncomputable section

abbrev InputsMsg := GadgetClaim × List E
abbrev FrontData := StackClaim × List RowOpening × KeccakResult × List InputsMsg

def frontData (p : Nat) : VerifierProgram FrontData := do
  let (o,β,cs) ← (do let o ← oodFrag p; let out ← productFrag p; return (o,out))
  let (os,k) ← rowKeccak p β cs
  let vs ← familyInputs p families
  return (o,os,k,vs)

def afterFamilies (n : Verifier.Subject) {h} (he : n.depth = 4+h) (d : Verifier.Digest)
    (q : Keccak.Candidate n) (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg) :=
  (¬keptWire n d q ∨ readWrong n q os ∨ ¬keccakClaims n q k) ∨
    ∃ v ∈ families.zip vs, inputWrong v.1 (stageStack n he q) v.2.1 v.2.2

private theorem stage_terminals {n : Verifier.Subject} {h} (he : n.depth = 4+h) (q : Keccak.Candidate n)
    (bad : tableWrong n q) : ∃ f ∈ families, terminalWrong f (stageStack n he q) := by
  have castBad {a b : Nat} (eq : a=b) (g : Records.Stack (2^a)) :
      (¬InnerRelation.BFTables g ∨ ¬InnerRelation.PWTable g) →
      ¬InnerRelation.BFTables (eq ▸ g : Records.Stack (2^b)) ∨ ¬InnerRelation.PWTable (eq ▸ g : Records.Stack (2^b)) := by
    cases eq; exact id
  obtain ⟨f,hw⟩ := gadget_entry (stageStack n he q) (castBad he _ bad)
  exact ⟨f,by cases f <;> simp [families],hw⟩

private theorem family_shape (p : Nat) (fs : List TerminalDraw.Family) :
    RetOK (fun vs => vs.length = fs.length) (familyInputs p fs) := by
  induction fs with
  | nil => exact RetOK.ret rfl
  | cons f fs ih =>
    unfold familyInputs
    rw [List.mapM_cons]
    exact RetOK.bind_true fun v => ih.bind fun vs hv => RetOK.ret (by simp [hv])

private theorem row_keccak_shapes (p : Nat) (β : E) (cs : List PointClaim) :
    RetOK (fun (os,k) => openingShape p os ∧ keccakShape p k) (rowKeccak p β cs) :=
  (row_returns p β cs).bind fun _os ho => (keccak_returns p).bind fun _k hk => RetOK.ret ⟨ho,hk⟩

/-- The whole executable prefix from the first grind to the four gadget targets, on one out-of-domain-selected stack. -/
def savedBy (n : Verifier.Subject) (o : StackClaim) (base : List Ev) :=
  ∃ z y, n.point base = some z ∧ n.answer base = some y ∧ o = oodClaim (List.ofFn z) y

def frontDataWith {U} (n : Verifier.Subject) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 53) (d : Verifier.Digest)
    {entry : List Ev → Prop} (O : OodStep U n d entry) :
    Spec (frontData n.depth) entry
      (fun (o,os,k,vs) hist => openingShape n.depth os ∧ keccakShape n.depth k ∧ vs.length = 4 ∧
        ∃ base, base <+: hist ∧ savedBy n o base ∧ selectedDoom n d base
          (fun q => afterFamilies n he d q os k vs))
      εmsg U (linearLead n.depth) := by
  have size : n.depth ≤ 53 := by lia
  let R := fun (v : StackClaim × E × List PointClaim) =>
    v.2.2.map (fun c => c.1.length) = Data.productRhos.map (·+n.depth)
  have ret : RetOK R (do let o ← oodFrag n.depth; let out ← productFrag n.depth; return (o,out)) :=
    RetOK.bind_true fun o => (product_lengths n.depth).bind fun out hs => RetOK.ret hs
  unfold frontData
  apply (withReturn (oodProductWith n size d O) ret).bind'
  rintro ⟨o,β,cs⟩
  by_cases shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+n.depth)
  · let F := fun (base : List Ev) => fun q => afterProducts n d q ∨
      ∃ v ∈ ProductDescent.tables.zip cs, leafWrong (selectedStack n q) β v
    let track := fun (base hist : List Ev) => base <+: hist ∧ savedBy n o base
    have stable (base : List Ev) : ∀ h l, track base h → track base (h++l) :=
      fun hist l ht => ⟨ht.1.trans (List.prefix_append ..),ht.2⟩
    let head := fun base => (withReturn (rowKeccakSpec (familyHead n.depth h families)
      (le_trans le_add_self (familyHead_le he hp families)) n size d base β cs shape)
      (row_keccak_shapes n.depth β cs)).frame (track base) (stable base)
    let remainingClaims := fun (base : List Ev) (out : List RowOpening × KeccakResult) =>
      fun q => tableWrong n q ∨ ¬keptWire n d q ∨ readWrong n q out.1 ∨ ¬keccakClaims n q out.2
    let mid := fun (out : List RowOpening × KeccakResult) hist => openingShape n.depth out.1 ∧
      keccakShape n.depth out.2 ∧ ∃ base, track base hist ∧ selectedDoom n d base (remainingClaims base out)
    apply ((Spec.exPre (fun base => (head base).mono (fun _ h => h)
      (fun out hist h => (show mid out hist from ⟨h.2.1.1,h.2.1.2,base,h.1,h.2.2⟩))
      le_rfl le_rfl le_rfl)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
    · rintro ⟨os,k⟩
      let keep := fun q => ¬keptWire n d q ∨ readWrong n q os ∨ ¬keccakClaims n q k
      let tail := fun base => (withReturn (familyInputsSpec n he hp d base families keep)
        (family_shape n.depth families)).frame (fun hist => track base hist ∧
          openingShape n.depth os ∧ keccakShape n.depth k) (fun _ _ h => ⟨stable _ _ _ h.1,h.2⟩)
      let post := fun (vs : List InputsMsg) hist => openingShape n.depth os ∧ keccakShape n.depth k ∧
        vs.length=4 ∧ ∃ base, base <+: hist ∧ savedBy n o base ∧
          selectedDoom n d base (fun q => afterFamilies n he d q os k vs)
      apply ((Spec.exPre (fun base => (tail base).mono (fun _ h => h)
        (fun vs hist h => (show post vs hist from ⟨h.1.2.1,h.1.2.2,h.2.1,base,h.1.1.1,h.1.1.2,h.2.2⟩))
        le_rfl le_rfl le_rfl)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
      · intro vs
        exact (Spec.ret (o,os,k,vs)).mono (fun _ h => h) (fun _ _ h => h) le_rfl le_rfl le_rfl
      · rintro hist ⟨ho,hk,base,hb,hd⟩
        refine ⟨base,⟨hb,ho,hk⟩,selected_map (fun q h => ?_) hd⟩
        rcases h with wrong|other
        · exact Or.inr (stage_terminals he q wrong)
        · exact Or.inl other
    · rintro hist ⟨_,base,hb,hs,ho,hd⟩
      exact ⟨base,⟨hb,ho⟩,hs,hd⟩
  · exact Spec.dead.mono (fun _ h => shape h.1) (fun _ _ h => h) le_rfl zero_le le_rfl

end
end MldsaGkr.Proof.Protocol
