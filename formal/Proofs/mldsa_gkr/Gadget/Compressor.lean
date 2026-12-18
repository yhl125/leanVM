module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Logic.Relation

@[expose] public section

namespace Gadget

theorem column_test {n s c : ℕ} (hs : s < 2^n) (hc : c < 2^n)
    (h : ∀ i < n, s.testBit i ≠ c.testBit i) : s + c = 2^n - 1 := by
  have heq : c = 2^n - (s + 1) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_succ hs]
    by_cases hi : i < n
    · specialize h i hi
      cases h₁ : s.testBit i <;> cases h₂ : c.testBit i <;> simp_all
    · have hc' : c < 2^i := hc.trans_le (Nat.pow_le_pow_right (by decide) (by lia))
      simp [hi, Nat.testBit_lt_two_pow hc']
  lia

theorem column_test_converse {n s c : ℕ} (hs : s < 2^n) (_hc : c < 2^n)
    (h : s + c = 2^n - 1) : ∀ i < n, s.testBit i ≠ c.testBit i := by
  have heq : c = 2^n - (s + 1) := by lia
  intro i hi
  rw [heq, Nat.testBit_two_pow_sub_succ hs]
  simp [hi]

private theorem csa_sum_bounded (n x y z : ℕ) (hx : x < 2^n) (hy : y < 2^n) (hz : z < 2^n) :
    x + y + z = (x ^^^ y ^^^ z) + 2 * ((x &&& y) ||| (x &&& z) ||| (y &&& z)) := by
  induction n generalizing x y z with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hx hy hz
    subst_vars
    rfl
  | succ n ih =>
    cases x using Nat.bitCasesOn with | bit a x =>
    cases y using Nat.bitCasesOn with | bit b y =>
    cases z using Nat.bitCasesOn with | bit c z =>
    simp only [Nat.bit_lt_two_pow_succ_iff] at hx hy hz
    specialize ih x y z hx hy hz
    simp only [Nat.xor_bit, Nat.land_bit, Nat.lor_bit]
    cases a <;> cases b <;> cases c <;> simp [Nat.bit] <;> lia

theorem csa_sum (x y z : ℕ) :
    x + y + z = (x ^^^ y ^^^ z) + 2 * ((x &&& y) ||| (x &&& z) ||| (y &&& z)) := by
  have bound := Nat.lt_two_pow_self (n := x + y + z)
  exact csa_sum_bounded (x + y + z) x y z (by lia) (by lia) (by lia)

abbrev Word (n : ℕ) := Fin (2^n)

def rowSum {n : ℕ} (rows : List (Word n)) : ℤ :=
  (rows.map fun r => (r.val : ℤ)).sum

def sumRow {n : ℕ} (x y z : Word n) : Word n :=
  ⟨x.val ^^^ y.val ^^^ z.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow x.isLt y.isLt) z.isLt⟩

def carryRow {n : ℕ} (x y z : Word n) : Word n :=
  ⟨(2 * ((x.val &&& y.val) ||| (x.val &&& z.val) ||| (y.val &&& z.val))) % 2^n,
    Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- A step may pick any three rows. The other rows pass through, with multiplicity. -/
inductive CompressStep (n : ℕ) : List (Word n) → List (Word n) → Prop where
  | replace {before after rest} (x y z : Word n)
      (hin : before.Perm (x :: y :: z :: rest))
      (hout : after.Perm (sumRow x y z :: carryRow x y z :: rest)) :
      CompressStep n before after

private theorem step_sum {n : ℕ} {before after : List (Word n)} (h : CompressStep n before after) :
    rowSum before ≡ rowSum after [ZMOD 2^n] := by
  obtain ⟨x, y, z, hin, hout⟩ := h
  unfold rowSum
  rw [(hin.map _).sum_eq, (hout.map _).sum_eq]
  simp only [List.map_cons, List.sum_cons, sumRow, carryRow, Int.natCast_emod, Nat.cast_pow,
    Nat.cast_ofNat, ← add_assoc]
  apply Int.ModEq.add_right
  rw [← Nat.cast_add, ← Nat.cast_add, csa_sum, Nat.cast_add]
  exact (Int.mod_modEq _ _).symm.add_left _

theorem compress_preserves_mod {n : ℕ} {before after : List (Word n)}
    (steps : Relation.ReflTransGen (CompressStep n) before after) :
    rowSum before ≡ rowSum after [ZMOD 2^n] := by
  induction steps with
  | refl => rfl
  | tail _ step ih => exact ih.trans (step_sum step)

theorem eq_zero_of_no_wrap {n : ℕ} {X : ℤ}
    (bound : |X| < 2^(n-1)) (h : X ≡ 0 [ZMOD 2^n]) : X = 0 :=
  Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp h)
    (bound.trans_le (by exact_mod_cast Nat.pow_le_pow_right (n := 2) (by decide) (Nat.sub_le n 1)))

private theorem cast_mask (n : ℕ) : ((2^n - 1 : ℕ) : ℤ) = 2^n - 1 := by
  simp [Nat.cast_sub (Nat.two_pow_pos n)]

theorem zero_test {n s c : ℕ} {X : ℤ} (hs : s < 2^n) (hc : c < 2^n)
    (lo : -(2^(n-1)) < X) (hi : X < 2^(n-1))
    (cols : ∀ i < n, s.testBit i ≠ c.testBit i)
    (h : (s : ℤ) + c ≡ X + 2^n - 1 [ZMOD 2^n]) : X = 0 := by
  apply eq_zero_of_no_wrap (n := n) (abs_lt.mpr ⟨lo, hi⟩)
  have hsum := congrArg (Nat.cast : ℕ → ℤ) (column_test hs hc cols)
  rw [Nat.cast_add, cast_mask] at hsum
  apply Int.modEq_zero_iff_dvd.mpr
  simpa [hsum, Int.modEq_iff_dvd] using h

theorem zero_test_complete {n s c : ℕ} {X : ℤ} (hs : s < 2^n) (hc : c < 2^n)
    (hX : X = 0) (h : (s : ℤ) + c ≡ X + 2^n - 1 [ZMOD 2^n]) :
    ∀ i < n, s.testBit i ≠ c.testBit i := by
  subst X
  have hs' : (s : ℤ) < 2^n := by exact_mod_cast hs
  have hc' : (c : ℤ) < 2^n := by exact_mod_cast hc
  have heq := Int.eq_zero_of_abs_lt_dvd h.dvd (by rw [abs_lt]; constructor <;> lia)
  apply column_test_converse hs hc
  have : (s : ℤ) + c = ((2^n - 1 : ℕ) : ℤ) := by rw [cast_mask]; lia
  exact_mod_cast this

end Gadget
