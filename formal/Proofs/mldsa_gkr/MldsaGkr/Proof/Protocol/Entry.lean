import MldsaGkr.Proof.Protocol.Product
import MldsaGkr.Proof.Keccak
import MldsaGkr.Reduction.GadgetLayer

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Bridge MldsaGkr.Reduction
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open scoped ENNReal Classical
noncomputable section

/-- All obligations other than the three tagged products on the selected stack. -/
def afterProducts (n : Verifier.Subject) (d : Verifier.Digest) (q : Keccak.Candidate n) : Prop :=
  let g := selectedStack n q
  ¬ ((∀ i t, ConstraintWiring.CubeRows g i t) ∧ InnerRelation.BFTables g ∧ InnerRelation.PWTable g ∧
    (∀ i f, ConstraintWiring.Equations g i f) ∧ PhysicalKeccak.Equations n (Keccak.stack n q) (innerBytes d))

theorem product_entry (n : Verifier.Subject) (d : Verifier.Digest) (h : List Ev) :
    n.good d h ∨ ∀ q, n.winner h = some q →
      afterProducts n d q ∨ ¬ProductShift.TaggedEqual (selectedStack n q) := by
  by_cases good : n.good d h
  · exact Or.inl good
  right
  intro q selected
  by_contra! both
  have rem := Classical.not_not.mp both.1
  obtain ⟨cu,bf,pw,source,ke⟩ := rem
  obtain ⟨mat,ball,hint⟩ := both.2
  exact good ⟨q,Keccak.stack n q,selected,Keccak.stackOf_eq n q,⟨bf,pw,cu,source,mat,ball,hint,ke⟩⟩

/-- An out-of-domain answer with SEP establishes the concrete precondition of the PRODUCT fragment. -/
def productFromSep (n : Verifier.Subject) (hp : n.depth ≤ 53)
    (d : Verifier.Digest) (h₀ : List Ev) :
    Spec (productFrag n.depth) (fun _ => n.separated h₀)
      (fun (β,cs) _ => n.separated h₀ ∧ (n.good d h₀ ∨ ∀ q, n.winner h₀ = some q →
        afterProducts n d q ∨ ∃ i ∈ ProductDescent.tables.zip cs, leafWrong (selectedStack n q) β i))
      εmsg (rawError (5720*2^n.depth)) (rowLead n.depth) := (productSpec n hp d h₀ (afterProducts n d)).mono
        (fun _ hs => ⟨hs,product_entry n d h₀⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end MldsaGkr.Proof.Protocol
