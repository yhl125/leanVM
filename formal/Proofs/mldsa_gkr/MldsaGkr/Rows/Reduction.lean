import MldsaGkr.Rows.Multiplier
import MldsaGkr.Rows.Responses
import MldsaGkr.Rows.Packets

namespace MldsaGkr.Rows.Parametric
open Gates MLDSA.Spec
variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def full (n : Nat) (a b : List B) : Program B (List B) := do
  let (s,c) ← add n a b default
  return s ++ [c]

def fold (r : List B) : Program B (List B) := do
  let lo := r.take 23
  let hi := r.drop 23
  let v ← full 10 (lo.drop 13) hi
  let (f, _) ← sub 24 (lo.take 13 ++ v) hi
  reduce f

def plus (a t : List B) : Program B (List B) := do
  reduce (← full 23 a t)

def minus (a t : List B) : Program B (List B) := do
  let (d, ge) ← sub 23 a t
  let fix := (List.range 23).map fun i => if q.testBit i then ~~~ge else default
  return (← add 23 d fix default).1

theorem full_eval (n : Nat) (a b : List Bool) (ha : a.length ≤ n) (hb : b.length ≤ n) :
    (full n a b).eval = bits (value a + value b) (n+1) := by
  have aa := (value_lt a).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
  have bb := (value_lt b).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
  have h := add_carry n a b ha hb
  simp only [full, Program.eval_bind, Program.eval_pure, show (default : Bool) = false by rfl]
  apply value_inj (by simp [h.1])
  rw [value_append, h.1, value, value, value_bits_lt _ _ (by rw [Nat.pow_succ]; omega)]
  simpa using h.2

theorem bits_drop (x i n : Nat) : (bits x (i+n)).drop i = bits (x/2^i) n := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_add, bits_succ, List.drop_succ_cons, ih, Nat.div_div_eq_div_mul, pow_succ']

theorem fold_eval (r : Nat) (hr : r < 2^26) :
    (fold (bits r 26)).eval = bits (r % q) 23 := by
  have hi : (bits r 26).drop 23 = bits (r/2^23) 3 := bits_drop r 23 3
  have mid : (bits r 23).drop 13 = bits (r/2^13) 10 := bits_drop r 13 10
  simp (disch := simp) only [fold, Program.eval_bind, bits_take, hi, mid, full_eval,
    Gates.eval_sub, value_append, value_bits, bits_length]
  let f := r%2^13 + 2^13*((r/2^13%2^10 + r/2^23%2^3)%2^11) - r/2^23%2^3
  have htop : r/2^23 < 8 := by omega
  have hmid : r/2^13%2^10 + r/2^23%2^3 < 2^11 := by omega
  have pieces : r = r%2^13 + 2^13*(r/2^13%2^10) + 2^23*(r/2^23) := by
    have h := Nat.mod_add_div (r/2^13) (2^10)
    rw [Nat.div_div_eq_div_mul, ← pow_add] at h
    omega
  have folded : f + q*(r/2^23) = r := by
    dsimp only [f, q]
    rw [Nat.mod_eq_of_lt hmid, Nat.mod_eq_of_lt (show r/2^23 < 2^3 from htop)]
    omega
  have hf : f < 2*q := by unfold q at folded ⊢; omega
  have modq : f % q = r % q := by
    exact (Nat.add_mul_mod_self_left f q (r/2^23)).symm.trans (congrArg (· % q) folded)
  have eq : 2^24 + (r%2^13 + 2^13*((r/2^13%2^10 + r/2^23%2^3)%2^11)) - r/2^23%2^3 =
      2^24 + f := by
    dsimp only [f]
    rw [Nat.mod_eq_of_lt hmid]
    omega
  rw [eq, ← bits_mod _ 24, Nat.add_mod_left, bits_mod, reduce_eval f hf, modq]

def sumWord (a t : Nat) := if q ≤ a+t then a+t-q else a+t
def diffWord (a t : Nat) := if t ≤ a then a-t else q+a-t

theorem plus_eval (a t : Nat) (ha : a < 2^23) (ht : t < q) :
    (plus (bits a 23) (bits t 23)).eval = bits (sumWord a t) 23 := by
  have ht' : t < 2^23 := by unfold q at ht; omega
  simp (disch := simp) only [plus, Program.eval_bind, full_eval, value_bits_lt _ _ ha, value_bits_lt _ _ ht']
  simp (disch := simp) only [reduce, Program.eval_bind, constant_bits, Gates.eval_sub, bits_take,
    eval_mux, value_bits, decide_eq_true_eq]
  unfold sumWord
  split
  all_goals
    unfold q at *
    apply value_inj (by simp)
    rw [value_bits, value_bits]
    split_ifs <;> omega

theorem minus_eval (a t : Nat) (ha : a < 2^23) (ht : t < q) :
    (minus (bits a 23) (bits t 23)).eval = bits (diffWord a t) 23 := by
  have ht' : t < 2^23 := by unfold q at ht; omega
  simp (disch := simp) only [minus, Program.eval_bind, Program.eval_pure, Gates.eval_sub,
    value_bits_lt _ _ ha, value_bits_lt _ _ ht', Gates.eval_add, value_bits,
    show (default : Bool) = false by rfl, Bool.toNat_false, Nat.add_zero]
  have adjust (ge : Bool) :
      value ((List.range 23).map fun i => if q.testBit i then ~~~ge else false) =
        if ge then 0 else q := by cases ge <;> decide
  simp only [adjust, diffWord, decide_eq_true_eq]
  apply value_inj (by simp)
  rw [value_bits, value_bits]
  unfold q at ht ⊢
  split_ifs <;> omega

theorem reduced (a t : Nat) (ha : a < 2^23) (ht : t < q) :
    sumWord a t < 2^23 ∧ diffWord a t < 2^23 ∧
    sumWord a t % q = (a+t) % q ∧ diffWord a t % q = (q+a-t) % q ∧
    (a < q → sumWord a t < q ∧ diffWord a t < q) := by
  unfold sumWord diffWord q at *
  split_ifs <;> omega

end MldsaGkr.Rows.Parametric
