import MldsaGkr.Proof.Keccak.Sets.Table
import MldsaGkr.Proof.Protocol.Product
import MldsaGkr.Reduction.Sets.Physical
import MldsaGkr.Proof.Sets.Verify

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Bridge.Sets (Stack Token encode position Products selected)
open MldsaGkr.Reduction
open Reduction.Sets
open MldsaGkr.Verifier (pinE_embed)
open Profiles (layout)
open MldsaGkr.Verifier (rawError)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open scoped ENNReal Classical
noncomputable section

variable (p : Params) (hp : Wide p) {d : Nat} (g : Stack (2^d))

private theorem count_le {A B : Type} (xs : Multiset A) (f : A → Option B)
    (ok : A → Prop) [DecidablePred ok] (off : ∀ a, ¬ok a → f a = none) :
    (xs.filterMap f).card ≤ (xs.filter ok).card := by
  induction xs using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases h : ok a
    · cases e : f a <;> simp [e,h] <;> omega
    · simpa [h,off _ h] using ih

private theorem card_le (t : ProductDescent.Tree) :
    letI := finite p t
    (tokens p g t).card ≤ Fintype.card (Input p t) * 2^d := by
  let _ := finite p t
  refine (count_le Finset.univ.val (tokenAt p g t) (fun _ => True) (by simp)).trans ?_
  simp [Nat.mul_comm]

set_option maxRecDepth 8192 in
private theorem hint_card : (tokens p g .hd).card ≤ p.ω * 2^d := by
  let keep := fun x : Fin (2^d) × Fin 128 => x.2.val < p.ω
  have h := count_le Finset.univ.val (tokenAt p g .hd) keep (by
    intro x hx
    simp only [keep] at hx
    simp [tokenAt,hx])
  have cap : (Finset.univ.filter (fun x : Fin 128 => x.val < p.ω)).card ≤ p.ω := by
    refine le_trans ?_ (Finset.card_range p.ω).le
    exact Finset.card_le_card_of_injOn (fun x : Fin 128 => x.val) (fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2) (fun _ _ _ _ e => Fin.ext e)
  change (tokens p g .hd).card ≤ (Finset.univ.filter keep).card at h
  rw [Finset.card_filter,Fintype.sum_prod_type] at h
  have each : (∑ x : Fin 128, if x.val < p.ω then 1 else 0 : Nat) ≤ p.ω := by
    rwa [Finset.card_filter] at cap
  refine h.trans ?_
  exact (Finset.sum_le_sum (fun _ _ => each)).trans (by simp [Nat.mul_comm])

theorem side_cards :
    (left p g).card ≤ (layout (variant p hp)).degree * 2^d ∧
    (right p g).card ≤ (layout (variant p hp)).degree * 2^d := by
  have L := Nat.add_le_add (Nat.add_le_add (card_le p g .xa) (card_le p g .sc)) (hint_card p g)
  have R := Nat.add_le_add (Nat.add_le_add (card_le p g .ah) (card_le p g .sj)) (card_le p g .rd)
  simp only [Input,Fintype.card_prod,Fintype.card_fin,← Nat.add_mul] at L R
  simp only [left,right,Multiset.card_add]
  exact ⟨L.trans (Nat.mul_le_mul_right _ (by rcases hp with rfl|rfl <;> decide +kernel)),
    R.trans (Nat.mul_le_mul_right _ (by rcases hp with rfl|rfl <;> decide +kernel))⟩

theorem degree_bounds :
    (ProductShift.product pinE_embed ((left p g).map encode)).natDegree ≤
      (layout (variant p hp)).degree * 2^d ∧
    (ProductShift.product pinE_embed ((right p g).map encode)).natDegree ≤
      (layout (variant p hp)).degree * 2^d := by
  simpa only [ProductShift.product,← CharTwo.sub_eq_add,
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,Multiset.card_map] using side_cards p hp g

/-- Equal polynomials need no exclusion. Only an accidental equality costs a shift draw. -/
def betaSpecAll (carry : Prop) :
    Spec sampleChallenge (fun _ => carry ∨ ¬ Products p g)
      (fun β _ => carry ∨ (¬ Products p g ∧ ShiftOK pinE_embed p g β))
      εmsg (rawError ((layout (variant p hp)).degree * 2^d)) 0 := by
  apply sampleCount
  rintro (hc | hw)
  · simp [hc]
  · by_cases eq : ProductShift.product pinE_embed ((left p g).map encode) =
        ProductShift.product pinE_embed ((right p g).map encode)
    · delta ShiftOK
      simp [hw,eq]
    · obtain ⟨hl,hr⟩ := degree_bounds p hp g
      refine (Finset.card_le_card ?_).trans (ProductTreeStep.agreeing_le eq hl hr)
      intro β h
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      by_contra ne
      simp only [Finset.mem_filter] at h
      exact h.2 (Or.inr ⟨hw,fun _ => ne⟩)

end
end MldsaGkr.Proof.Protocol.Physical
