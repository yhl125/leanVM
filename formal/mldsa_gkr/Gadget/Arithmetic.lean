module

public import Gadget.Compressor
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

namespace Gadget

abbrev q : ℕ := 8380417

namespace M

def residual (a b : Word 23) (ζ : Fin q) (a' : Word 23) (k : Word 24) : ℤ :=
  ((a.val + ζ.val * b.val : ℕ) : ℤ) - a'.val - (k.val : ℤ) * q

private theorem mulAdd_le (a b : Word 23) (ζ : Fin q) :
    a.val + ζ.val * b.val ≤ (2^23 - 1) + (q - 1) * (2^23 - 1) :=
  Nat.add_le_add (Nat.le_sub_one_of_lt a.isLt)
    (Nat.mul_le_mul (Nat.le_sub_one_of_lt ζ.isLt) (Nat.le_sub_one_of_lt b.isLt))

theorem no_wrap (a b : Word 23) (ζ : Fin q) (a' : Word 23) (k : Word 24) :
    |residual a b ζ a' k| < (2 : ℤ)^(48-1 : ℕ) := by
  have hu := mulAdd_le a b ζ
  have ha := a'.isLt
  have hk := k.isLt
  rw [abs_lt]
  norm_num [residual, q] at hu ⊢
  lia

end M

namespace T

def residual (a a' b' : Word 23) (ep em : Bool) : ℤ :=
  2 * (a.val : ℤ) - a'.val - b'.val - (ep.toNat : ℤ) * q + (em.toNat : ℤ) * q

theorem no_wrap (a a' b' : Word 23) (ep em : Bool) :
    |residual a a' b' ep em| < (2 : ℤ)^(26-1 : ℕ) := by
  have ha := a.isLt
  have ha' := a'.isLt
  have hb' := b'.isLt
  rw [abs_lt]
  cases ep <;> cases em <;> norm_num [residual, q] <;> lia

end T

namespace Pointwise

def products (A Z : Fin 4 → Word 23) (C T : Word 23) : ℤ :=
  ((∑ j, (A j).val * (Z j).val : ℕ) : ℤ) - (C.val * T.val : ℕ)

def residual (A Z : Fin 4 → Word 23) (C T Y : Word 23) (K : Word 26) : ℤ :=
  products A Z C T - Y.val - ((K.val : ℤ) - q) * q

private theorem products_bounds (A Z : Fin 4 → Word 23) (C T : Word 23) {u : ℕ}
    (hA : ∀ j, (A j).val ≤ u) (hZ : ∀ j, (Z j).val ≤ u) (hC : C.val ≤ u) (hT : T.val ≤ u) :
    -((u * u : ℕ) : ℤ) ≤ products A Z C T ∧ products A Z C T ≤ 4 * ((u * u : ℕ) : ℤ) := by
  have hs : ∑ j, (A j).val * (Z j).val ≤ 4 * (u * u) := calc
    _ ≤ ∑ _ : Fin 4, u * u := Finset.sum_le_sum fun j _ => Nat.mul_le_mul (hA j) (hZ j)
    _ = _ := by simp
  have hct := Nat.mul_le_mul hC hT
  unfold products
  lia

theorem no_wrap (A Z : Fin 4 → Word 23) (C T Y : Word 23) (K : Word 26) :
    |residual A Z C T Y K| < (2 : ℤ)^(51-1 : ℕ) := by
  have word_le (w : Word 23) : w.val ≤ 2^23 - 1 := Nat.le_sub_one_of_lt w.isLt
  have hb := products_bounds A Z C T (fun j => word_le (A j)) (fun j => word_le (Z j))
    (word_le C) (word_le T)
  have hY := Y.isLt
  have hK := K.isLt
  rw [abs_lt]
  norm_num [residual, q] at hb ⊢
  lia

end Pointwise
end Gadget
