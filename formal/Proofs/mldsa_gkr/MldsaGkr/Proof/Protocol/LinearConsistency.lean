import MldsaGkr.Proof.Protocol.CompiledMatrix
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front
open scoped ENNReal
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

private def concreteLinearSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Verifier.Subject) {h} (he : n.depth=4+h)
    (hp : n.depth ≤ 53) (d : Verifier.Digest) (q : Keccak.Candidate n) (keep : Prop)
    (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg) (ho : openingShape n.depth os)
    (hk : keccakShape n.depth k) (hs : List.Forall₂ (boundaryShape n.depth) families vs) :=
  linearMatrixSpec T hT n hp d q keep os k vs (publicRows n.val n.depth d os k vs)
    (by rw [he] at ho hk hs ⊢
        exact matrix_public n.val d os k vs ho hk hs)
    (by rw [he] at ho hk hs ⊢
        exact matrix_coefficient n.val d os k vs ho hk hs)

/-- Both remaining slice families use the candidate fixed by the out-of-domain answer. -/
def lincheckSpec (T : ℝ≥0∞) (hT : T ≤ εmsg) (n : Verifier.Subject) {h} (he : n.depth=4+h) (hp : n.depth ≤ 53)
    (d : Verifier.Digest) (base : List Ev) (os : List RowOpening) (k : KeccakResult) (vs : List InputsMsg)
    (ho : openingShape n.depth os) (hk : keccakShape n.depth k)
    (hs : List.Forall₂ (boundaryShape n.depth) families vs) :
    Spec (lincheckFrag n.val n.depth d os k vs)
      (fun _ => selectedDoom n d base (fun q => afterFamilies n he d q os k vs))
      (fun (ra,sa) _ => ra.length=16+n.depth ∧ sa.length=64 ∧ n.separated base ∧
        (n.good d base ∨ finalDoom n base ra k.point (sliceMsg sa) (sliceMsg k.slices))) εmsg (linearLead n.depth) T := by
  let B := fun q => ¬slicesTrue (Keccak.height n) (Keccak.qk n (Keccak.stack n q)) k.point k.slices
  have len : vs.length=4 := hs.length_eq.symm
  have saved : List.ofFn (sliceMsg k.slices)=k.slices := ofFn_getD hk.2.2
  have finish {ra sa} (s : n.separated base) (h :
      n.good d base ∨ ∀ q, n.winner base=some q →
        slices (n.depth+10) ra q ≠ sliceMsg sa ∨ B q) :
      n.separated base ∧ (n.good d base ∨ finalDoom n base ra k.point (sliceMsg sa) (sliceMsg k.slices)) := by
    apply slice_routes hk.2.1 s
    simpa only [saved] using h
  cases sel : n.winner base with
  | none =>
    let dummy : Keccak.Candidate n := ⟨Vector.replicate _ 0⟩
    apply ((concreteLinearSpec T hT n he hp d dummy True os k vs ho hk hs).frame
      (fun _ => n.separated base) (fun _ _ s => s)).mono
      (fun _ pre => ⟨pre.1,Or.inl trivial⟩) _ le_rfl le_rfl le_rfl
    rintro ⟨ra,sa⟩ _ ⟨sep,lr,ls,_⟩
    exact ⟨lr,ls,finish sep (Or.inr fun q eq => by rw [sel] at eq; contradiction)⟩
  | some q =>
    apply ((concreteLinearSpec T hT n he hp d q (n.good d base ∨ B q) os k vs ho hk hs).frame
      (fun _ => n.separated base) (fun _ _ s => s)).mono _ _ le_rfl le_rfl le_rfl
    · rintro _ ⟨sep,hg|wrong⟩
      · exact ⟨sep,Or.inl (Or.inl hg)⟩
      · exact ⟨sep,(linear_entry n he d q os k vs ho hk len (wrong q sel)).imp_left Or.inr⟩
    · rintro ⟨ra,sa⟩ _ ⟨sep,lr,ls,(good|b)|a⟩
      · exact ⟨lr,ls,finish sep (Or.inl good)⟩
      · exact ⟨lr,ls,finish sep (Or.inr fun q' eq => by
          obtain rfl := Option.some.inj (sel.symm.trans eq); exact Or.inr b)⟩
      · exact ⟨lr,ls,finish sep (Or.inr fun q' eq => by
          obtain rfl := Option.some.inj (sel.symm.trans eq); exact Or.inl a)⟩

end
end MldsaGkr.Proof.Protocol

