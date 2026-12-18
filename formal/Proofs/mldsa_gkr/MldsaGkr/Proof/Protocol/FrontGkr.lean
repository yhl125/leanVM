import MldsaGkr.Proof.Protocol.Prefix
import MldsaGkr.Proof.Protocol.RowConstraints
import MldsaGkr.Proof.Protocol.StageTargets

namespace MldsaGkr.Proof.Protocol

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Bridge MldsaGkr.Reduction
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
open scoped ENNReal
noncomputable section

def withReturn {P : VerifierProgram α} {pre post ε lead tail} (S : Spec P pre post ε lead tail)
    {Q : α → Prop} (ok : RetOK Q P) :
    Spec P pre (fun a h => Q a ∧ post a h) ε lead tail :=
  { S with post := fun hr he hd => ⟨ok _ _ he,S.post hr he hd⟩ }

def selectedDoom (n : Verifier.Subject) (d : Verifier.Digest) (base : List Ev) (F : Keccak.Candidate n → Prop) :=
  n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q → F q)

theorem selected_map {n d base F H} (f : ∀ q, F q → H q) :
    selectedDoom n d base F → selectedDoom n d base H :=
  fun h => ⟨h.1,h.2.imp_right fun hs q eq => f q (hs q eq)⟩

def keptWire (n : Verifier.Subject) (d : Verifier.Digest) (q : Keccak.Candidate n) :=
  (∀ i f, ConstraintWiring.Equations (selectedStack n q) i f) ∧
  KeccakGkr.wiringHolds n (Keccak.stack n q) (innerBytes d) 17 ∧
  KeccakGkr.wiringHolds n (Keccak.stack n q) (innerBytes d) 18

def tableWrong (n : Verifier.Subject) (q : Keccak.Candidate n) :=
  ¬InnerRelation.BFTables (selectedStack n q) ∨ ¬InnerRelation.PWTable (selectedStack n q)

def initialKeccak (n : Verifier.Subject) (q : Keccak.Candidate n) :=
  ZeroOn (Keccak.delta n (Keccak.stack n q)) [] (n.depth+13)

def readWrong (n : Verifier.Subject) (q : Keccak.Candidate n) (os : List RowOpening) :=
  ∃ o ∈ os, o.value ≠ openingValue (selectedStack n q) o

def keccakClaims (n : Verifier.Subject) (q : Keccak.Candidate n) (k : KeccakResult) :=
  let g := Keccak.stack n q
  slicesTrue (Keccak.height n) (Keccak.qk n g) k.point k.slices ∧ Keccak.wireTrue n g k.inst k.out

private theorem split_after_products {n d q} (h : afterProducts n d q) :
    (tableWrong n q ∨ ¬keptWire n d q ∨ ¬initialKeccak n q) ∨
      ∃ i t, ¬ConstraintWiring.CubeRows (selectedStack n q) i t := by
  by_contra! ok
  obtain ⟨⟨bf,pw⟩,hw,hk⟩ : (InnerRelation.BFTables (selectedStack n q) ∧ InnerRelation.PWTable (selectedStack n q))
      ∧ keptWire n d q ∧ initialKeccak n q := by simpa [tableWrong] using ok.1
  obtain ⟨first,second⟩ := (Keccak.keccak_table_iff n (Keccak.stack n q)).mpr hk
  have heads := KeccakGkr.keccak_wiring_iff n (Keccak.stack n q) (innerBytes d)
  exact h ⟨ok.2,bf,pw,hw.1,first,second,heads.1.mp hw.2.1,heads.2.mp hw.2.2⟩

def rowKeccak (p : Nat) (β : E) (cs : List PointClaim) :
    VerifierProgram (List RowOpening × KeccakResult) := do
  let os ← rowcheckFrag p β cs
  let k ← keccakFrag p
  return (os,k)

/-- inner's row constraints and Keccak in transcript order, with all four deterministic carry relations. -/
def rowKeccakSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Verifier.Subject) (hp : n.depth ≤ 53)
    (d : Verifier.Digest) (base : List Ev) (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+n.depth)) :
    Spec (rowKeccak n.depth β cs)
      (fun _ => selectedDoom n d base fun q => afterProducts n d q ∨
        ∃ v ∈ ProductDescent.tables.zip cs, leafWrong (selectedStack n q) β v)
      (fun (os,k) _ => selectedDoom n d base fun q =>
        tableWrong n q ∨ ¬keptWire n d q ∨ readWrong n q os ∨ ¬keccakClaims n q k) εmsg (rowLead n.depth) T := by
  let R := fun q => tableWrong n q ∨ ¬keptWire n d q ∨ ¬initialKeccak n q
  unfold rowKeccak
  apply ((rowcheckSpec n hp d base β cs shape R).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
  · intro os
    let carry := fun q => ¬(tableWrong n q ∨ ¬keptWire n d q ∨ readWrong n q os)
    apply ((Keccak.keccakSpec_framed n base d carry T hT).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
    · intro k
      apply (Spec.ret (os,k)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
      rintro h ⟨hs,hg|post⟩
      · exact ⟨hs,Or.inl hg⟩
      refine ⟨hs,Or.inr fun q selected => ?_⟩
      by_contra! ok
      obtain ⟨hsl,hw⟩ := ok.2.2.2
      exact post q selected ⟨hsl,hw,by simpa [carry] using And.intro ok.1 (And.intro ok.2.1 ok.2.2.1)⟩
    · rintro h ⟨hs,hg|post⟩
      · exact ⟨hs,Or.inl hg⟩
      refine ⟨hs,Or.inr fun q selected ⟨zero,keep⟩ => ?_⟩
      rcases post q selected with (tw|wire|ke)|rd
      · exact keep (Or.inl tw)
      · exact keep (Or.inr (Or.inl wire))
      · exact ke zero
      · exact keep (Or.inr (Or.inr rd))
  · intro h
    apply selected_map
    intro q bad
    rcases bad with bad|leaf
    · exact (split_after_products bad).imp_right Or.inl
    · exact Or.inr (Or.inr leaf)

def families : List TerminalDraw.Family := [.eightButterflies,.fourButterflies,.oneButterfly,.pw]
def familyInputs (p : Nat) (fs : List TerminalDraw.Family) := fs.mapM (fun f => gadgetFrag p (stage f))

def familyHead (p h : Nat) : List TerminalDraw.Family → ℝ≥0∞
  | [] => linearLead p
  | f::_ => familyLead h f

theorem familyHead_le {p h : Nat} (he : p = 4+h) (hp : 4+h ≤ 53) (fs : List TerminalDraw.Family) :
    rawError 2 + familyHead p h fs ≤ εmsg := by
  cases fs with
  | cons f _ => exact familyLead_le hp f
  | nil =>
    rw [familyHead,linearLead,raw_add]
    apply raw_le
    change 2 + (20 + p + 684) ≤ 2^64
    omega

/-- Following the four families preserves earlier false input claims while processing the remaining terminals. -/
def familyInputsSpec (n : Verifier.Subject) {h : Nat} (he : n.depth = 4+h) (hp : 4+h ≤ 53)
    (d : Verifier.Digest) (base : List Ev) (fs : List TerminalDraw.Family) (keep : Keccak.Candidate n → Prop) :
    Spec (familyInputs n.depth fs)
      (fun _ => selectedDoom n d base fun q => keep q ∨ ∃ f ∈ fs, terminalWrong f (stageStack n he q))
      (fun out _ => selectedDoom n d base fun q => keep q ∨
        ∃ v ∈ fs.zip out, inputWrong v.1 (stageStack n he q) v.2.1 v.2.2) εmsg (familyHead n.depth h fs) (linearLead n.depth) := by
  induction fs generalizing keep with
  | nil => exact (Spec.ret []).mono (fun _ => selected_map fun _ => by simp) (fun _ _ h => h) le_rfl le_rfl le_rfl
  | cons f fs ih =>
    unfold familyInputs
    rw [List.mapM_cons]
    let later := fun q => ∃ other ∈ fs, terminalWrong other (stageStack n he q)
    apply ((gadgetSpec (familyHead n.depth h fs) (familyHead_le he hp fs) n he hp d base f (fun q => keep q ∨ later q)).mono _
      (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
    · rintro ⟨c,vs⟩
      apply ((ih (fun q => keep q ∨ inputWrong f (stageStack n he q) c vs)).mono _
        (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
      · intro outs
        apply (Spec.ret ((c,vs)::outs)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
        intro _
        apply selected_map
        rintro q ((rest|here)|⟨v,hv,wrong⟩)
        · exact Or.inl rest
        · exact Or.inr ⟨(f,c,vs),List.mem_cons_self,here⟩
        · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,wrong⟩
      · intro _
        apply selected_map
        rintro q ((rest|later)|here)
        · exact Or.inl (Or.inl rest)
        · exact Or.inr later
        · exact Or.inl (Or.inr here)
    · intro _
      apply selected_map
      rintro q (rest|⟨other,mem,wrong⟩)
      · exact Or.inl (Or.inl rest)
      rcases List.mem_cons.mp mem with rfl|mem
      · exact Or.inr wrong
      · exact Or.inl (Or.inr ⟨other,mem,wrong⟩)

end
end MldsaGkr.Proof.Protocol

