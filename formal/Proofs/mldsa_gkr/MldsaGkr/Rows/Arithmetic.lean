import MldsaGkr.Rows.Semantics

namespace MldsaGkr.Rows

@[simp] theorem bits_length (x n : Nat) : (bits x n).length = n := by simp [bits]

theorem bits_succ (x n : Nat) : bits x (n+1) = x.testBit 0 :: bits (x/2) n := by
  simp [bits, List.range_succ_eq_map, Function.comp_def, Nat.testBit_succ]

theorem bits_mod (x n : Nat) : bits (x % 2^n) n = bits x n := by
  unfold bits
  apply List.map_congr_left
  intro i hi
  simp [Nat.testBit_mod_two_pow, List.mem_range.mp hi]

theorem value_bits_lt (x n : Nat) (h : x < 2^n) : value (bits x n) = x := by
  induction n generalizing x with
  | zero => simp [bits, value]; symm; simpa using h
  | succ n ih =>
    rw [bits_succ, value, ih (x/2) (by rw [Nat.pow_succ] at h; lia), Nat.testBit_zero]
    by_cases he : x % 2 = 1 <;> simp [he] <;> lia

@[simp] theorem value_bits (x n : Nat) : value (bits x n) = x % 2^n := by
  rw [← bits_mod x n, value_bits_lt _ _ (Nat.mod_lt _ (by positivity))]

@[simp] theorem value_nil : value [] = 0 := rfl

theorem value_lt (xs : List Bool) : value xs < 2^xs.length := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    simp only [List.length_cons, Nat.pow_succ, value]
    cases b <;> simp <;> lia

@[simp] theorem value_zeros (n : Nat) : value (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, value, ih]

@[simp] theorem value_append (a b : List Bool) :
    value (a ++ b) = value a + 2^a.length * value b := by
  induction a with
  | nil => simp
  | cons h t ih =>
    simp only [List.cons_append, List.length_cons, value, ih, Nat.pow_succ]
    simp [Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm, Nat.add_assoc]

theorem value_flip (xs : List Bool) :
    value (xs.map (~~~ ·)) + value xs = 2^xs.length-1 := by
  induction xs with
  | nil => decide
  | cons b bs ih =>
    have hp : 0 < 2^bs.length := Nat.two_pow_pos _
    simp only [List.map_cons, List.length_cons, value, Nat.pow_succ]
    cases b <;> change _ + 2 * _ + (_ + 2 * _) = _ <;>
      simp only [show (~~~false : Bool).toNat = 1 by rfl,
        show (~~~true : Bool).toNat = 0 by rfl, Bool.toNat_false, Bool.toNat_true] <;> lia

@[simp] theorem bits_take (x n k : Nat) (h : k ≤ n) : (bits x n).take k = bits x k := by
  simp only [bits, ← List.map_take, List.take_range, Nat.min_eq_left h]

private theorem value_head (xs : List Bool) :
    value xs = (xs.headD false).toNat + 2 * value xs.tail := by cases xs <;> rfl

namespace Gates

@[simp] theorem eval_and (p q : Bool) : (andBit p q).eval = p &&& q := rfl

@[simp] theorem constant_bits (x n : Nat) : constant (B := Bool) x n = bits x n := by
  unfold constant
  have h (b : Bool) : (if b then ~~~(default : Bool) else default) = b := by cases b <;> rfl
  simp only [h]; exact List.map_id _

/-- The two outputs of Appendix A's full adder account for the whole integer sum. -/
private theorem fullAdder (p q c : Bool) :
    (p ^^^ q ^^^ c).toNat + 2 * (((p ^^^ c) &&& (q ^^^ c)) ^^^ c).toNat =
      p.toNat + q.toNat + c.toNat := by cases p <;> cases q <;> cases c <;> rfl

theorem eval_add (n : Nat) (xs ys : List Bool) (c : Bool)
    (hx : xs.length ≤ n) (hy : ys.length ≤ n) :
    (add n xs ys c).eval = (bits (value xs + value ys + c.toNat) n,
      decide (2^n ≤ value xs + value ys + c.toNat)) := by
  induction n generalizing xs ys c with
  | zero =>
    simp only [Nat.le_zero, List.length_eq_zero_iff] at hx hy
    subst xs; subst ys; cases c <;> rfl
  | succ n ih =>
    let p := xs.headD false
    let q := ys.headD false
    let carry := ((p ^^^ c) &&& (q ^^^ c)) ^^^ c
    let total := value xs + value ys + c.toNat
    have hsum : total = (p ^^^ q ^^^ c).toNat +
        2 * (value xs.tail + value ys.tail + carry.toNat) := by
      have hf := fullAdder p q c
      have ha := value_head xs
      have hb := value_head ys
      change value xs = p.toNat + _ at ha
      change value ys = q.toNat + _ at hb
      change _ + 2 * carry.toNat = _ at hf
      dsimp only [total]; lia
    have low : total.testBit 0 = (p ^^^ q ^^^ c) := by
      rw [Nat.testBit_zero, hsum]
      cases (p ^^^ q ^^^ c) <;> simp
    have half : total/2 = value xs.tail + value ys.tail + carry.toNat := by
      have base (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
      have := base (p ^^^ q ^^^ c)
      lia
    simp only [add, Program.eval_bind, Program.eval_pure, eval_and]
    change ((p ^^^ q ^^^ c) :: (add n xs.tail ys.tail carry).eval.1,
        (add n xs.tail ys.tail carry).eval.2) = (bits total (n+1), decide _)
    rw [ih _ _ _ (by simp; lia) (by simp; lia), ← half, bits_succ, low]
    change (_, decide (2^n ≤ total/2)) = (_, decide (2^(n+1) ≤ total))
    congr 1
    apply decide_eq_decide.mpr
    rw [Nat.pow_succ]; lia

theorem eval_sub (w : Nat) (xs ys : List Bool) (hx : xs.length ≤ w) (hy : ys.length ≤ w) :
    (sub w xs ys).eval = (bits (2^w + value xs - value ys) w, decide (value ys ≤ value xs)) := by
  let padded := ys ++ List.replicate (w-ys.length) false
  have plen : padded.length = w := by simp [padded]; lia
  have hv : value padded = value ys := by simp [padded]
  have hf := value_flip padded
  rw [hv, plen] at hf
  have hp := Nat.two_pow_pos w
  change (add w xs (padded.map (~~~ ·)) true).eval = _
  rw [eval_add _ _ _ _ hx (by simp [plen])]
  simp only [Bool.toNat_true]
  have hs : value xs + value (padded.map (~~~ ·)) + 1 = 2^w + value xs - value ys := by lia
  apply Prod.ext
  · exact congrArg (fun n => bits n w) hs
  · apply decide_eq_decide.mpr; lia

theorem eval_mux (sel : Bool) (hi lo : List Bool) (h : hi.length = lo.length) :
    (mux sel hi lo).eval = if sel then hi else lo := by
  induction hi generalizing lo with
  | nil =>
    have he : lo = [] := List.length_eq_zero_iff.mp h.symm
    subst lo; cases sel <;> rfl
  | cons a as ih =>
    cases lo with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [mux, Program.eval_bind, Program.eval_pure, eval_and, ih _ h]
      cases sel <;> cases a <;> cases b <;> rfl

end Gates
end MldsaGkr.Rows
