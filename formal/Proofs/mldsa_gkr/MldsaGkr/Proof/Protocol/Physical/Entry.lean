import MldsaGkr.Proof.Protocol.Physical.Product
import MldsaGkr.Proof.Keccak.SetsLinear.Keccak

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Bridge.Sets (Products position)
open Reduction.Sets
open MldsaGkr.Reduction
open Verifier.Sets
open MldsaGkr.Verifier (rawError)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open scoped ENNReal Classical
noncomputable section

variable (p : Params) (hp : Wide p) (n : Subject (variant p hp)) (d : Verifier.Digest)

/-- The same candidate remains fixed for the five local checks and the statement tree. -/
def afterProducts (q : Candidate n.toHeaderShape.toShape) : Prop :=
  let g := selectedStack p hp n q
  ¬ (Ready p g ∧ (∀ i, Terminals p (position g i)) ∧ (∀ i, Halves p (position g i)) ∧
     (∀ i, HashWords p (position g i)) ∧ TreeWords p n.val g (Verifier.innerBytes d))

theorem product_entry (h : List Ev) :
    n.good d h ∨ ∀ q, n.winner h = some q →
      afterProducts p hp n d q ∨ ¬ Products p (selectedStack p hp n q) := by
  by_cases good : n.good d h
  · exact Or.inl good
  right
  intro q selected
  by_contra! both
  obtain ⟨⟨cu,w⟩,t,k,hash,tree⟩ := Classical.not_not.mp both.1
  apply good
  refine ⟨q,selectedStack p hp n q,selected,stackOf_eq _ q,?_⟩
  rw [params_variant]
  exact ⟨fun i => position_good hp (cu i) (w i) (k i) (hash i) (t i),both.2,statement hp tree⟩

def productFromSep (hd : n.depth ≤ 23) (h₀ : List Ev) :
    Spec (productFrag (variant p hp) n.depth) (fun _ => n.separated h₀)
      (fun (β,cs) _ => n.separated h₀ ∧ (n.good d h₀ ∨ ∀ q, n.winner h₀ = some q →
        afterProducts p hp n d q ∨ ∃ i ∈ ProductDescent.tables.zip cs,
          leafWrong p (selectedStack p hp n q) β i))
      εmsg (rawError ((Profiles.layout (variant p hp)).degree*2^n.depth)) (rowLead p hp n.depth) :=
  (productSpec p hp n hd d h₀ (afterProducts p hp n d) (fun _ h => (Classical.not_not.mp h).1)).mono
    (fun _ hs => ⟨hs,product_entry p hp n d h₀⟩) (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end MldsaGkr.Proof.Protocol.Physical
