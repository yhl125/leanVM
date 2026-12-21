import MldsaGkr.Reduction.TerminalDraw
import MldsaGkr.Reduction.ProductTreeStep.Round
import MldsaGkr.Reduction.GadgetLayer.Cube

namespace MldsaGkr.Reduction.Sets
open TerminalDraw (Bits address weight)
open ProductTreeStep
open Finset

noncomputable section
variable {E : Type} [Field E]

private theorem low_address {d : Nat} (z : Bool) (b : Bits d) :
    (address (d+1) (Fin.cons z b)).val = (if z then 1 else 0) + 2*(address d b).val := by
  simp only [TerminalDraw.address_val, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ, pow_zero, pow_succ', mul_sum, mul_ite, mul_zero]

theorem cube_sum {d : Nat} (r : Fin d → E) (a : Table E) :
    mle (List.ofFn r) a = ∑ b : Bits d, weight r b * a (address d b).val := by
  induction d generalizing a with
  | zero =>
    simp [weight]
  | succ d ih =>
    rw [List.ofFn_succ,mle_cons,ih,ih]
    let w := fun i (b : Bool) => if b then r i else 1-r i
    change _ = GadgetLayer.weighted w (fun b => a (address _ b).val)
    rw [GadgetLayer.weighted_cons]
    simp only [GadgetLayer.weighted, blend, lo, hi, weight, w, Fin.tail_def,
      low_address, Bool.false_eq_true, ↓reduceIte, zero_add, add_comm 1]

private theorem joined_address {l d : Nat} (x : Bits l) (y : Bits d) :
    (address _ (Fin.append x y)).val = (address l x).val + 2^l * (address d y).val := by
  simp only [TerminalDraw.address_val,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_sum,mul_ite,mul_zero]

-- Local row bits precede position bits at every leaf, including identity leaves.
theorem split_sum {l d : Nat} (x : Fin l → E) (y : Fin d → E) (a : Table E) :
    mle (List.ofFn x ++ List.ofFn y) a =
    ∑ i : Bits d, weight y i *
      ∑ r : Bits l, weight x r * a ((address l r).val + 2^l*(address d i).val) := by
  have point : List.ofFn (Fin.append x y) = List.ofFn x ++ List.ofFn y := by
    rw [List.ofFn_add]
    have low (i : Fin l) : Fin.append x y (i.castLE (Nat.le_add_right l d)) = x i :=
      Fin.append_left x y i
    simp only [low,Fin.append_right]
  rw [← point,cube_sum,← (Fin.appendEquiv l d).sum_comp,Fintype.sum_prod_type, sum_comm]
  simp only [Fin.appendEquiv,Equiv.coe_fn_mk,joined_address,weight,
    Fin.prod_univ_add, Fin.append_left, Fin.append_right, mul_sum, mul_assoc, mul_left_comm]

-- Only the all-ones slice contributes along omitted coordinates.
theorem padded_sum {l skip d : Nat} (x : Fin l → E) (y : Fin d → E) (a : Table E) :
    (∑ i : Bits d, ∑ s : Bits skip, ∑ r : Bits l,
      ((∏ j, if s j then (1:E) else 0) * weight y i * weight x r) *
        a ((address l r).val + 2^l*(address d i).val)) = mle (List.ofFn x ++ List.ofFn y) a := by
  rw [split_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (fun _ => true)]
  · simp [mul_sum,mul_assoc]
  · intro s _ ne
    obtain ⟨j,h⟩ := Function.ne_iff.mp ne
    have z : (∏ j, if s j then (1:E) else 0) = 0 := prod_eq_zero (mem_univ j) (ite_eq_right h)
    simp [z]
  · simp

theorem descent_sum (rs : List E) (a : Table E) :
    mle rs (parent a) = partialSum rs (lo a) (hi a) := rfl

theorem prepend_pair (rs : List E) (t : E) (a : Table E) :
    mle (t::rs) a = blend t (mle rs (lo a)) (mle rs (hi a)) := mle_cons t rs a

end
end MldsaGkr.Reduction.Sets
