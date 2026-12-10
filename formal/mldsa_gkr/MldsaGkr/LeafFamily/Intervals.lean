import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic

namespace MldsaGkr.LeafFamily

/-- The greatest exponent allowed by the remaining length and alignment.
At zero every power divides the base, just as in the generator's zero branch. -/
def width (lo hi : Nat) := Nat.findGreatest (fun w => 2^w ∣ lo) (hi-lo).log2

theorem aligned (lo hi : Nat) : 2^(width lo hi) ∣ lo :=
  Nat.findGreatest_spec (P := fun w => 2^w ∣ lo) (Nat.zero_le _) (by simp)

theorem fits {lo hi : Nat} (h : lo < hi) : lo + 2^(width lo hi) ≤ hi := by
  have := (Nat.le_log2 (by omega : hi-lo ≠ 0)).1
    (Nat.findGreatest_le (P := fun w => 2^w ∣ lo) (hi-lo).log2)
  unfold width
  omega

structure Block where
  base : Nat
  width : Nat

def Block.stop (b : Block) := b.base + 2^b.width

def intervals (lo hi : Nat) : List Block :=
  if lo < hi then
    ⟨lo, width lo hi⟩ :: intervals (lo + 2^(width lo hi)) hi
  else []
termination_by hi-lo
decreasing_by have := Nat.two_pow_pos (width lo hi); omega

theorem intervals_cover (lo hi x : Nat) :
    (∃ b ∈ intervals lo hi, b.base ≤ x ∧ x < b.stop) ↔ lo ≤ x ∧ x < hi := by
  rw [intervals]
  split
  · rename_i h
    have ih := intervals_cover (lo + 2^(width lo hi)) hi x
    have hs := fits h
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, ih]
    have := Nat.two_pow_pos (width lo hi)
    simp only [Block.stop]
    omega
  · simp; omega
termination_by hi-lo
decreasing_by have := Nat.two_pow_pos (width lo hi); omega

end MldsaGkr.LeafFamily
