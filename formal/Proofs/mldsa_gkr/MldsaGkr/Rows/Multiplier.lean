import MldsaGkr.Rows.Parametric

namespace MldsaGkr.Rows.Parametric
open Gates

variable {B : Type} [Inhabited B] [XorOp B]

-- The high carry becomes bit 22 of the next accumulator. The low bit is final.
def multiply (x : List B) : List B → List B → Program B (List B)
  | [], acc => pure acc
  | b :: bs, acc => do
    let part ← sequence (fun a => andBit a b) x
    let (out, c) ← add 23 acc part default
    let rest ← multiply x bs (out.tail ++ [c])
    return out.headD default :: rest

def product (x y : List B) := multiply x y (List.replicate 23 default)

theorem add_carry (n : Nat) (a b : List Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    let r := (add n a b false).eval
    r.1.length = n ∧ value r.1 + 2^n * r.2.toNat = value a + value b := by
  rw [Gates.eval_add _ _ _ _ ha hb]
  have aa := (value_lt a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have bb := (value_lt b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  simp only [Bool.toNat_false, Nat.add_zero, bits_length, value_bits, true_and]
  by_cases h : 2^n ≤ value a + value b
  · rw [decide_eq_true h, Bool.toNat_true, Nat.mul_one, Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega : value a + value b - 2^n < 2^n)]
    omega
  · simp [h, Nat.mod_eq_of_lt (lt_of_not_ge h)]

theorem partial_value (x : List Bool) (b : Bool) :
    value (x.map (fun a => a &&& b)) = value x * b.toNat := by
  induction x with
  | nil => simp
  | cons a x ih =>
    rw [List.map_cons, value, ih, value]
    cases a <;> cases b <;> simp +decide

theorem multiply_eval (x y acc : List Bool) (hx : x.length = 23) (ha : acc.length = 23) :
    (multiply x y acc).eval.length = 23+y.length ∧
    value (multiply x y acc).eval = value acc + value x * value y := by
  induction y generalizing acc with
  | nil => simp [multiply, ha]
  | cons b bs ih =>
    have h : (multiply x (b::bs) acc).eval =
        let row := (add 23 acc (x.map fun a => a &&& b) false).eval
        row.1.headD false :: (multiply x bs (row.1.tail ++ [row.2])).eval := by
      simp only [multiply, Program.eval_bind, Program.eval_pure, map_eval, eval_and]
      rfl
    rw [h]
    have hr := add_carry 23 acc (x.map fun a => a &&& b) ha.le (by simp [hx])
    generalize (add 23 acc (x.map fun a => a &&& b) false).eval = row at *
    obtain ⟨_ | ⟨lo,rest⟩,carry⟩ := row
    · simp at hr
    dsimp only [List.length_cons] at hr
    have len : rest.length = 22 := by omega
    obtain ⟨size,total⟩ := ih (rest ++ [carry]) (by simp [len])
    simp only [List.headD_cons, List.tail_cons, List.length_cons, size]
    refine ⟨by omega, ?_⟩
    rw [value, total, value_append, len, value, value, value]
    rw [value, partial_value] at hr
    rw [Nat.mul_add _ _ (2 * value bs)]
    rw [Nat.mul_left_comm (value x) 2]
    omega

theorem product_eval (x y : List Bool) (hx : x.length = 23) (hy : y.length = 23) :
    (product x y).eval.length = 46 ∧ value (product x y).eval = value x * value y := by
  simpa only [hy, product, show (default : Bool) = false by rfl, value_zeros, Nat.zero_add] using
    multiply_eval x y (List.replicate 23 false) hx (by simp)

end MldsaGkr.Rows.Parametric
