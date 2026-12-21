import MldsaGkr.Rows.Arithmetic
import MldsaGkr.Rows.Templates
import MLDSA.Lemmas.Params

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Gates

def Wide (p : Params) := p = p65 ∨ p = p87

theorem wide65 : Wide p65 := .inl rfl
theorem wide87 : Wide p87 := .inr rfl

theorem admissible {p : Params} (hp : Wide p) : p.Admissible := by
  rcases hp with rfl | rfl
  · exact admissible65
  · exact admissible87

def word (col : Nat → Bool) (s w : Nat) := bitValue (fun i => col (s+i)) w

theorem word_lt (col : Nat → Bool) (s w : Nat) : word col s w < 2^w := bitValue_lt _ _

theorem word_bits (col : Nat → Bool) (s w : Nat) :
    wires col s w = bits (word col s w) w := by
  apply List.map_congr_left
  intro i hi
  exact (bitValue_testBit (fun b => col (s+b)) w i (List.mem_range.mp hi)).symm

theorem copied {col : Nat → Bool} {s w x : Nat} (h : wires col s w = bits x w) :
    word col s w = x % 2^w := by
  have e := congrArg value h
  rwa [word_bits, value_bits_lt _ _ (word_lt ..), value_bits] at e

-- A successful inspection constrains every supplied AND column and the ports read from them.
theorem assigned {c : Circuit Bool} {col : Nat → Bool} {s w : Nat}
    (valid : c.accepts (wires col s w) (fun _ => True)) :
    (∀ b ∈ c.eval.1, b = false) ∧ (c.read col s).2 = c.eval.2 := by
  apply (Program.exists_accepts c (fun ps => (c.read col s).2 = ps)).mp
  obtain ⟨cs, ps, res, zero, _⟩ := valid
  refine ⟨_, cs, ps, res, zero, ?_⟩
  cases hi : c.inspect (wires col s w) with
  | none => simp [Circuit.residuals, hi] at res
  | some pair =>
    obtain ⟨ands, zs, os⟩ := pair
    simp [Circuit.residuals, hi] at res
    rw [Program.read_of_inspect _ _ _ _ _ _ hi, ← res.2]

def sequence {α β B : Type} (f : α → Program B β) : List α → Program B (List β)
  | [] => pure []
  | x :: xs => do return (← f x) :: (← sequence f xs)

theorem map_eval {α β : Type} (xs : List α) (f : α → Program Bool β) :
    (sequence f xs).eval = xs.map (fun x => (f x).eval) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sequence, ih]

theorem not_bool (x : Bool) : (~~~x) = !x := rfl
theorem and_bool (x y : Bool) : (x &&& y) = (x && y) := rfl

theorem eval_ands (xs : List Bool) (acc : Bool) :
    (xs.foldlM andBit acc).eval = (acc && xs.all id) := by
  induction xs generalizing acc with
  | nil => cases acc <;> rfl
  | cons a as ih => simp [List.foldlM_cons, ih, and_bool, Bool.and_assoc]

theorem eqc_bits (x y : Nat) (hx : x < 256) (hy : y < 256) :
    (eqc (bits x 8) (bits y 8)).eval = decide (x = y) := by
  have eqs_all (xs ys : List Bool) (h : xs.length = ys.length) :
      ((xs.zipWith (fun x y => ~~~(x ^^^ y)) ys).all id) = decide (xs = ys) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp_all
    | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
        have hh : xs.length = ys.length := by simpa using h
        cases x <;> cases y <;> simp +decide [ih _ hh]
  let eqs := (bits x 8).zipWith (fun x y => ~~~(x ^^^ y)) (bits y 8)
  have hlen : eqs.length = 8 := by simp [eqs]
  have hh : (eqc (bits x 8) (bits y 8)).eval = eqs.all id := by
    change (eqs.tail.foldlM andBit (eqs.headD false)).eval = _
    rw [eval_ands]
    cases hq : eqs with
    | nil => simp [hq] at hlen
    | cons => rfl
  rw [hh, eqs_all _ _ (by simp)]
  apply decide_eq_decide.mpr
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  simpa only [value_bits_lt x 8 hx, value_bits_lt y 8 hy] using congrArg value e

theorem all_xor_zero (xs ys : List Bool) (h : xs.length = ys.length) :
    (∀ b ∈ xs.zipWith (· ^^^ ·) ys, b = false) ↔ value xs = value ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp, ih _ h, value]
      cases a <;> cases b <;> simp +decide <;> lia

end MldsaGkr.Rows.Parametric
