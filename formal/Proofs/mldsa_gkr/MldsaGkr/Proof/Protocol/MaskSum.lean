module

public import MldsaGkr.Reduction.SelectionHandoff
import all MldsaGkr.Reduction.SelectionHandoff

public section
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction.SelectionHandoff Finset
variable {E : Type*} [Field E]
theorem masked (u : Point E) (mask : Nat) :
    (∑ i : Fin 256, if mask.testBit i.val then bins u i else 0) = tapWeight u mask := by
  let f (i : Fin 256) := if mask.testBit i.val then bins u i else 0
  have h : maskSum u mask = ∑ i, f i :=
    calc
      maskSum u mask = ∑ p : Fin 64 × Fin 4, f (finProdFinEquiv p) := by
        simp only [maskSum,subset,nibble_bit,Fintype.sum_prod_type,f]
      _ = _ := (finProdFinEquiv (m := 64) (n := 4)).sum_comp f
  change (∑ i, f i) = _
  rw [←h,maskSum_eq,tapWeight_eq]


end MldsaGkr.Proof.Protocol
