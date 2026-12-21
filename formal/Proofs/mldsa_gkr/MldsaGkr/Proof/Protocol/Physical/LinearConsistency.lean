import MldsaGkr.Proof.Protocol.LinearConsistency
import MldsaGkr.Proof.Protocol.Physical.CompiledMatrix

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
noncomputable section
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open Verifier.Sets (Subject Candidate)
variable (P : Params) (hp : Wide P)
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private def concreteLinearSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Subject (variant P hp)) {h} (he : n.depth=4+h)
    (hd : n.depth ≤ 23) (d : Verifier.Digest) (q : Candidate n.toShape) (keep : Prop)
    (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg) (ho : openingShape (variant P hp) n.depth os)
    (hk : keccakShape P hp n.depth k) (hs : List.Forall₂ (boundaryShape n.depth) families vs) :=
  linearMatrixSpec P hp T hT n hd d q keep os k vs (publicRows (variant P hp) n.val n.depth d os k vs)
    (by rw [he] at ho hk hs ⊢
        exact matrix_public (variant P hp) n.val d os k vs ho hk.1.2 hs)
    (by rw [he] at ho hk hs ⊢
        exact matrix_coefficient (variant P hp) n.val d os k vs ho hk.1.2 hs)

/-- Both remaining slice families use the candidate fixed by the out-of-domain answer. -/
def lincheckSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Subject (variant P hp)) {h} (he : n.depth=4+h) (hd : n.depth ≤ 23)
    (d : Verifier.Digest) (base : List Ev) (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg)
    (ho : openingShape (variant P hp) n.depth os) (hk : keccakShape P hp n.depth k)
    (hs : List.Forall₂ (boundaryShape n.depth) families vs) :
    Spec (Verifier.Sets.lincheckFrag (variant P hp) n.val n.depth d os k vs)
      (fun _ => selectedDoom n d base (fun q => afterFamilies P hp n he d q os k vs))
      (fun (ra,sa) _ => ra.length=17+n.depth ∧ sa.length=64 ∧ n.separated base ∧
        (n.good d base ∨ finalDoom P hp n base ra k.point (sliceMsg sa) (sliceMsg k.slices))) εmsg (linearLead (variant P hp) n.depth) T := by
  let B := fun q => ¬slicesTrue (Verifier.Sets.height (variant P hp) n.toShape) (Keccak.Sets.qk n.toShape (selectedStack P hp n q)) k.point k.slices
  have len : vs.length=4 := hs.length_eq.symm
  have saved : List.ofFn (sliceMsg k.slices)=k.slices := ofFn_getD hk.2.2
  have finish {ra sa} (s : n.separated base) (h :
      n.good d base ∨ ∀ q, n.winner base=some q →
        slices (n.depth+11) ra q ≠ sliceMsg sa ∨ B q) :
      n.separated base ∧ (n.good d base ∨ finalDoom P hp n base ra k.point (sliceMsg sa) (sliceMsg k.slices)) := by
    apply slice_routes P hp hk.2.1 s
    simpa only [saved] using h
  cases sel : n.winner base with
  | none =>
    let dummy : Candidate n.toShape := ⟨Vector.replicate _ 0⟩
    apply ((concreteLinearSpec P hp T hT n he hd d dummy True os k vs ho hk hs).frame
      (fun _ => n.separated base) (fun _ _ s => s)).mono
      (fun _ pre => ⟨pre.1,Or.inl trivial⟩) _ le_rfl le_rfl le_rfl
    rintro ⟨ra,sa⟩ _ ⟨sep,lr,ls,_⟩
    exact ⟨lr,ls,finish sep (Or.inr fun q eq => by rw [sel] at eq; contradiction)⟩
  | some q =>
    apply ((concreteLinearSpec P hp T hT n he hd d q (n.good d base ∨ B q) os k vs ho hk hs).frame
      (fun _ => n.separated base) (fun _ _ s => s)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨sep,hg|wrong⟩
      · exact ⟨sep,Or.inl (Or.inl hg)⟩
      · exact ⟨sep,(linear_entry P hp n he d q os k vs ho hk len (wrong q sel)).imp_left Or.inr⟩
    · rintro ⟨ra,sa⟩ _ ⟨sep,lr,ls,(good|b)|a⟩
      · exact ⟨lr,ls,finish sep (Or.inl good)⟩
      · exact ⟨lr,ls,finish sep (Or.inr fun q' eq => by
          obtain rfl := Option.some.inj (sel.symm.trans eq); exact Or.inr b)⟩
      · exact ⟨lr,ls,finish sep (Or.inr fun q' eq => by
          obtain rfl := Option.some.inj (sel.symm.trans eq); exact Or.inl a)⟩

end
end MldsaGkr.Proof.Protocol.Physical
