import MldsaGkr.Proof.Keccak.Sets.Spec
import MldsaGkr.Proof.Keccak.SetsLinear.Live
import MldsaGkr.Proof.Protocol.FrontGkr
import MldsaGkr.Proof.Protocol.Physical.Prefix
import MldsaGkr.Proof.Protocol.Physical.RowConstraints
import MldsaGkr.Proof.Protocol.Physical.StageTargets
import MldsaGkr.Proof.Protocol.Physical.LinearKeccak

namespace MldsaGkr.Proof.Protocol.Physical

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Bridge MldsaGkr.Reduction
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound VerifierProgram
open scoped ENNReal
noncomputable section

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open Verifier.Sets (Subject Candidate Kind)
open Row
open Bridge.Sets (position)
open Keccak.SetsLinear (halves hash_words tree_words TableZero)
variable (P : Params) (hp : Wide P)

def selectedDoom {v : Variant} (n : Subject v) (d : Verifier.Digest) (base : List Ev)
    (F : Candidate n.toHeaderShape.toShape → Prop) :=
  n.separated base ∧ (n.good d base ∨ ∀ q, n.winner base = some q → F q)

theorem selected_map {v : Variant} {n : Subject v} {d base F H} (f : ∀ q, F q → H q) :
    selectedDoom n d base F → selectedDoom n d base H :=
  fun h => ⟨h.1,h.2.imp_right fun hs q eq => f q (hs q eq)⟩

variable (n : Subject (variant P hp))

def keptWire (d : Verifier.Digest) (q : Candidate n.toHeaderShape.toShape) :=
  let g := selectedStack P hp n q
  (∀ i, Reduction.Sets.LinearBits P (position g i)) ∧
  headOK (variant P hp) n.toShape g ∧ digestOK (variant P hp) n.toShape g d

def tableWrong (q : Candidate n.toHeaderShape.toShape) :=
  ¬ ∀ i, Reduction.Sets.Terminals P (position (selectedStack P hp n q) i)

def initialKeccak (q : Candidate n.toHeaderShape.toShape) :=
  TableZero P hp n.toShape (selectedStack P hp n q)

def readWrong (q : Candidate n.toHeaderShape.toShape) (os : List RowOpening) :=
  ∃ o ∈ os, o.value ≠ openingValue (selectedStack P hp n q) o

def keccakClaims (q : Candidate n.toHeaderShape.toShape) (k : KeccakResult) :=
  let g := selectedStack P hp n q
  slicesTrue (Verifier.Sets.height (variant P hp) n.toShape) (Keccak.Sets.qk n.toShape g) k.point k.slices ∧
    Keccak.Sets.wireTrue P hp n.toShape g k.inst k.out

private theorem split_after_products (hd : n.depth ≤ 23) {d q} (h : afterProducts P hp n d q) :
    (tableWrong P hp n q ∨ ¬keptWire P hp n d q ∨ ¬initialKeccak P hp n q) ∨
      ∃ i, ¬Reduction.Sets.Cubes P (position (selectedStack P hp n q) i) := by
  by_contra! ok
  obtain ⟨⟨tables,⟨pins,heads,digest⟩,zero⟩,cubes⟩ := ok
  unfold digestOK at digest
  rw [params_variant] at digest
  exact h ⟨⟨cubes,pins⟩,Classical.not_not.mp tables,halves P hp _ _ zero,
    fun i => hash_words P hp _ _ i heads zero (pins i),
    tree_words P hp _ _ (by change 17+n.depth ≤ 40; omega) heads zero d digest⟩

def rowKeccak (p : Nat) (β : E) (cs : List PointClaim) :
    VerifierProgram (List RowOpening × KeccakResult) := do
  let os ← Verifier.Sets.rowcheckFrag (variant P hp) p β cs
  let k ← Verifier.Sets.keccakFrag (variant P hp) p
  return (os,k)

/-- inner's row constraints and Keccak in transcript order, with all four deterministic carry relations. -/
def rowKeccakSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (hd : n.depth ≤ 23)
    (d : Verifier.Digest) (base : List Ev) (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos (variant P hp)).map (·+n.depth)) :
    Spec (rowKeccak P hp n.depth β cs)
      (fun _ => selectedDoom n d base fun q => afterProducts P hp n d q ∨
        ∃ v ∈ ProductDescent.tables.zip cs, leafWrong P (selectedStack P hp n q) β v)
      (fun (os,k) _ => selectedDoom n d base fun q =>
        tableWrong P hp n q ∨ ¬keptWire P hp n d q ∨ readWrong P hp n q os ∨ ¬keccakClaims P hp n q k) εmsg (rowLead P hp n.depth) T := by
  let R := fun q => tableWrong P hp n q ∨ ¬keptWire P hp n d q ∨ ¬initialKeccak P hp n q
  unfold rowKeccak
  apply ((rowcheckSpec P hp n hd d base β cs shape R).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
  · intro os
    let carry := fun q => ¬(tableWrong P hp n q ∨ ¬keptWire P hp n d q ∨ readWrong P hp n q os)
    apply ((Keccak.Sets.keccakSpec_framed P hp n base d carry T hT).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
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
    · exact (split_after_products P hp n hd bad).imp_right Or.inl
    · exact Or.inr (Or.inr leaf)

abbrev families := Verifier.Sets.families
def linearLead (v : Variant) (p : Nat) := rawError (LinearConsistency.drawDim p + ((layout v).linearItems-1))
variable (v : Variant)
def familyInputs (p : Nat) (fs : List Kind) := fs.mapM (fun f => Verifier.Sets.gadgetFrag v p f)

def familyHead (p h : Nat) : List Kind → ℝ≥0∞
  | [] => linearLead v p
  | f::_ => familyLead h f

theorem familyHead_le {p h : Nat} (he : p = 4+h) (hp : 4+h ≤ 23) (fs : List Kind) :
    rawError 2 + familyHead v p h fs ≤ εmsg := by
  cases fs with
  | cons f _ => exact familyLead_le hp f
  | nil =>
    rw [familyHead,linearLead,raw_add]
    apply raw_le
    have : (layout v).linearItems ≤ 777 := by cases v <;> decide
    rw [show LinearConsistency.drawDim p = 20+p by rfl]
    omega

/-- Following the four families preserves earlier false input claims while processing the remaining terminals. -/
def familyInputsSpec (n : Subject v) {h : Nat} (he : n.depth = 4+h) (hp : 4+h ≤ 23)
    (d : Verifier.Digest) (base : List Ev) (fs : List Kind) (keep : Candidate n.toShape → Prop) :
    Spec (familyInputs v n.depth fs)
      (fun _ => selectedDoom n d base fun q => keep q ∨ ∃ f ∈ fs, terminalWrong v f (stageStack v n he q))
      (fun out _ => selectedDoom n d base fun q => keep q ∨
        ∃ w ∈ fs.zip out, inputWrong v w.1 (stageStack v n he q) w.2.1 w.2.2) εmsg (familyHead v n.depth h fs) (linearLead v n.depth) := by
  induction fs generalizing keep with
  | nil => exact (Spec.ret []).mono (fun _ => selected_map fun _ => by simp) (fun _ _ h => h) le_rfl le_rfl le_rfl
  | cons f fs ih =>
    unfold familyInputs
    rw [List.mapM_cons]
    let later := fun q => ∃ other ∈ fs, terminalWrong v other (stageStack v n he q)
    apply ((gadgetSpec v (familyHead v n.depth h fs) (familyHead_le v he hp fs) n he hp d base f (fun q => keep q ∨ later q)).mono _
      (fun _ _ h => h) le_rfl le_rfl le_rfl).bind'
    · rintro ⟨c,vs⟩
      apply ((ih (fun q => keep q ∨ inputWrong v f (stageStack v n he q) c vs)).mono _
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
end MldsaGkr.Proof.Protocol.Physical
