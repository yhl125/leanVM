import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Log

/-! The local basis is LSB first. Truncation is a lookup guard, never a rescaling. -/
namespace MldsaGkr.Contraction

variable {E : Type}

section
variable [Zero E] [One E] [Add E] [Mul E]

def chi : List E → Nat → E
  | [], _ => 1
  | x :: xs, i => (if i % 2 = 0 then 1 + x else x) * chi xs (i / 2)

def live (w : Nat) (xs : List E) (i : Nat) : E :=
  if i < w then chi xs i else 0

def splitLive (w : Nat) (xs : List E) (i : Nat) : E :=
  let k := xs.length / 2
  if i < w then chi (xs.drop k) (i / 2^k) * chi (xs.take k) (i % 2^k) else 0

end

variable [Field E]

theorem chi_append (xs ys : List E) (i : Nat) :
    chi (xs ++ ys) i = chi xs (i % 2^xs.length) * chi ys (i / 2^xs.length) := by
  induction xs generalizing i with
  | nil => simp [chi]
  | cons x xs ih =>
    simp only [List.cons_append, List.length_cons, chi, ih, pow_succ',
      Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul, mul_assoc]

theorem live_prefix (w : Nat) (xs : List E) : splitLive w xs = live w xs := by
  funext i
  have h := chi_append (xs.take (xs.length / 2)) (xs.drop (xs.length / 2)) i
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega)] at h
  simp only [splitLive, live, h, mul_comm]

/-- Extending a half appends two complete blocks in the order used by Form.basis. -/
def half (xs : List E) :=
  xs.foldl (fun out x => out.map ((1+x) * ·) ++ out.map (x * ·)) [1]

theorem half_table (xs : List E) :
    half xs = (List.range (2^xs.length)).map (chi xs) := by
  induction xs using List.reverseRecOn with
  | nil => simp [half, chi]
  | append_singleton xs x ih =>
    have step : half (xs ++ [x]) =
        (half xs).map ((1+x) * ·) ++ (half xs).map (x * ·) := by simp [half]
    rw [step, ih, List.length_append, List.length_singleton, pow_succ, Nat.mul_two,
      List.range_add, List.map_append, List.map_map, List.map_map, List.map_map]
    congr 1 <;> apply List.map_congr_left <;> intro i hi <;>
      have h := List.mem_range.mp hi <;>
      simp [chi_append, Nat.add_div_left _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, chi, mul_comm]

theorem tensor_entry (xs : List E) (w i : Nat) (bits : xs.length = Nat.clog 2 w)
    (hi : i < w) :
    let k := xs.length / 2
    let low := half (xs.take k)
    let high := half (xs.drop k)
    high.getD (i / low.length) 0 * low.getD (i % low.length) 0 = live w xs i := by
  let k := xs.length / 2
  have hk : k ≤ xs.length := by unfold k; omega
  have top : i / 2^k < 2^(xs.length-k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel hk, bits]
    exact hi.trans_le (Nat.le_pow_clog (by decide) w)
  unfold k at hk top
  rw [← live_prefix]
  dsimp only
  simp only [half_table, List.length_map, List.length_range, List.length_take,
    Nat.min_eq_left hk, List.length_drop, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range top, List.getElem?_range (Nat.mod_lt i (Nat.two_pow_pos (xs.length/2))),
    Option.map_some, Option.getD_some, splitLive, hi, ite_true]

/-- An interned expression is looked up once for each occurrence, including repeats. -/
theorem intern_uses {α : Type} [DecidableEq α] (terms : List α) (eval : α → E) :
    let pool := terms.dedup
    (terms.map fun t => (pool.map eval).getD (pool.idxOf t) 0) = terms.map eval := by
  apply List.map_congr_left
  intro t ht
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf (List.mem_dedup.mpr ht)]
  rfl

theorem free_bits [CharP E 2] (xs : List E) (k i : Nat) (hk : k ≤ xs.length) :
    ∑ j ∈ Finset.range (2^k), chi xs (2^k * i + j) = chi (xs.drop k) i := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp at hk
    | cons x xs =>
      have pair (n : Nat) :
          ∑ j ∈ Finset.range (2*n), chi (x :: xs) (2^(k+1)*i+j) =
          ∑ j ∈ Finset.range n, chi xs (2^k*i+j) := by
        induction n with
        | zero => simp
        | succ n hn =>
          rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, hn,
            Finset.sum_range_succ, add_assoc, pow_succ', mul_assoc,
            show 2 * (2^k * i) + 2 * n = 2 * (2^k * i + n) by ring,
            show 2 * (2^k * i) + (2 * n + 1) = 2 * (2^k * i + n) + 1 by ring]
          have hd (m : Nat) : (2*m+1)/2 = m := by omega
          simp [chi, hd, add_mul, add_assoc, CharTwo.add_self_eq_zero]
      rw [show 2^(k+1) = 2*2^k by rw [pow_succ']] at *
      exact (pair (2^k)).trans (ih xs (by simpa using hk))

/-- In the selector, the high ordinal bits follow the free bits, then the stage bits. -/
theorem selector_fiber [CharP E 2] (lo hi stage : List E) (v h : Nat)
    (hv : v < 2^hi.length) :
    ∑ j ∈ Finset.range (2^lo.length),
      chi (lo ++ (hi ++ stage)) (2^lo.length * (v + 2^hi.length * h) + j) =
      chi hi v * chi stage h := by
  rw [free_bits _ _ _ (by simp), List.drop_left, chi_append]
  have eq := (Nat.div_mod_unique (Nat.two_pow_pos _ : 0 < 2^hi.length)).mpr
    (show v + 2^hi.length * h = v + 2^hi.length * h ∧ v < 2^hi.length from ⟨rfl,hv⟩)
  rw [eq.1, eq.2]

/-- Sums in a consecutive x-power run are consumed highest power first. -/
def horner (x : E) (s : List E) := s.reverse.foldl (fun a t => a*x + t) 0

def powerDot (x : E) : List E → E → E
  | [], _ => 0
  | t :: ts, base => t*base + powerDot x ts (base*x)

theorem horner_run (x : E) (s : List E) (base : E) : horner x s * base = powerDot x s base := by
  induction s generalizing base with
  | nil => simp [horner, powerDot]
  | cons t ts ih =>
    rw [powerDot, ← ih]
    simp only [horner, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    ring

end MldsaGkr.Contraction
