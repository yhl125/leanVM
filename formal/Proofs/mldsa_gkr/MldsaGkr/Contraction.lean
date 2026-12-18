import MldsaGkr.Contraction.Correspondence

/-! Conditional correspondence for one fixed image and decoder, independently of count.
This module is an additional import target and does not enter the release gate. -/
namespace MldsaGkr.Contraction

theorem single_program {E X : Type} [Field E] [CharP E 2] (g : Program E)
    (vm : Machine E X) (h : Implements g vm) :
    (∀ n, 1 ≤ n → n ≤ 2^24 → LC g vm n) ∧ NC g vm ∧
    (∀ a, vm.enough g.image a →
      ((executes g vm a ∧ vm.checkRoot g.image a) ↔
       (verifyNode g original a ∧ finalCheck g a))) :=
  ⟨single_LC g vm h,single_NC g vm h,root_iff g vm h⟩

end MldsaGkr.Contraction
