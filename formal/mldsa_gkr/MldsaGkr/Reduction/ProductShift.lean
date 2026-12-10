import MldsaGkr.Reduction.ProductShift.Physical
import Mathlib.Algebra.CharP.Two
import MldsaGkr.Reduction.ProductTreeStep.Round

namespace MldsaGkr.Reduction.ProductShift
open MldsaGkr.Bridge Records Polynomial

variable {E : Type*} [Field E] [CharP E 2] (embed : BitVec 64 ↪ E)

/-- Missing rows contribute the empty product. In characteristic two the
    constant coefficient of each monic factor is the embedded word itself. -/
noncomputable def product (s : Multiset (BitVec 64)) : E[X] :=
  ((s.map embed).map fun a => X + C a).prod

private theorem product_sub (s : Multiset (BitVec 64)) :
    product embed s = ((s.map embed).map fun a => X - C a).prod := by
  simp only [product, sub_eq_add_neg, CharTwo.neg_eq]

variable {p : Nat} (g : Stack (2^p))

omit [CharP E 2] in
theorem six_products :
    product embed (leftWords g) =
      product embed (PhysicalProducts.words g .xa) * product embed (PhysicalProducts.words g .sc) *
      product embed (PhysicalProducts.words g .hd) ∧
    product embed (rightWords g) =
      product embed (PhysicalProducts.words g .ah) * product embed (PhysicalProducts.words g .sj) *
      product embed (PhysicalProducts.words g .rd) := by
  simp [product, leftWords, rightWords]

theorem tagged_product_eq_iff_all :
    product embed (leftWords g) = product embed (rightWords g) ↔ TaggedEqual g := by
  rw [← words_eq_iff_all g]
  constructor
  · intro h
    apply Multiset.map_injective embed.injective
    simpa only [product_sub, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots h
  · exact congrArg (product embed)

theorem degree_bounds :
    (product embed (leftWords g)).natDegree ≤ 5720 * 2^p ∧
    (product embed (rightWords g)).natDegree ≤ 5159 * 2^p := by
  simpa only [product_sub, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map] using side_cards g

variable [Fintype E] [DecidableEq E]

/-- One comparison, using the same shift for every physical leaf. -/
noncomputable def badShifts : Finset E := Finset.univ.filter fun β =>
  (product embed (leftWords g)).eval β = (product embed (rightWords g)).eval β

theorem bad_shifts_le_all (bad : ¬ TaggedEqual g) :
    (badShifts embed g).card ≤ 5720 * 2^p := by
  obtain ⟨hl, hr⟩ := degree_bounds embed g
  exact ProductTreeStep.agreeing_le (fun h => bad ((tagged_product_eq_iff_all embed g).mp h))
    hl (hr.trans (Nat.mul_le_mul_right _ (by decide : 5159 ≤ 5720)))

end MldsaGkr.Reduction.ProductShift
