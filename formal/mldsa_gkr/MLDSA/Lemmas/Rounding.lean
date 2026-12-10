module

public import MLDSA.Spec.Rounding
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.SplitIfs

@[expose] public section

namespace MLDSA.Lemmas.Rounding
open MLDSA.Spec

/-- Canonical reconstruction and the exact, high-bit-dependent low-bit range. -/
def Constraints (r : Zq) (p : Int × Int) : Prop :=
  (r.val : Int) = (p.1 * (2 * (γ₂ : Int)) + p.2) % (q : Int) ∧
  0 ≤ p.1 ∧ p.1 < (m : Int) ∧
  -(γ₂ : Int) ≤ p.2 ∧ p.2 ≤ (γ₂ : Int) ∧
  (p.2 = -(γ₂ : Int) → p.1 = 0)

/-- L1: Decompose satisfies reconstruction and all canonical range constraints. -/
theorem decompose_constraints (r : Zq) : Constraints r (Decompose r) := by
  let : NeZero q := ⟨by decide⟩
  have hx : (r.val : Int) < 8380417 := by
    have := ZMod.val_lt r
    change r.val < 8380417 at this
    lia
  have hn : 0 ≤ (r.val : Int) := Int.natCast_nonneg _
  unfold Constraints Decompose centeredMod
  generalize (r.val : Int) = x at *
  norm_num [q, γ₂, m]
  split_ifs <;> simp_all <;> lia

/-- The constraints determine the Decompose pair uniquely. -/
theorem decompose_unique (r : Zq) : ∃! p : Int × Int, Constraints r p := by
  refine ⟨Decompose r, decompose_constraints r, ?_⟩
  intro p hp
  have hd := decompose_constraints r
  rcases p with ⟨a, b⟩
  rcases hpair : Decompose r with ⟨c, d⟩
  rw [hpair] at hd
  dsimp [Constraints] at hp hd
  norm_num [q, γ₂, m] at hp hd
  have hsum : a * 190464 + b = c * 190464 + d := by
    by_cases ha : 0 ≤ a * 190464 + b <;>
      by_cases hc : 0 ≤ c * 190464 + d <;> lia
  have heq : a = c ∧ b = d := by lia
  rcases heq with ⟨rfl, rfl⟩
  rfl

/-- L2b: exactly one constrained pair, with the circuit's stated hint output. -/
theorem useHint_unique (r : Zq) (h : Bool) :
    ∃! p : Int × Int, Constraints r p ∧
      UseHint h r =
        if h then
          if p.2 > 0 then (p.1 + 1) % (m : Int) else (p.1 - 1) % (m : Int)
        else p.1 := by
  refine ⟨Decompose r, ⟨decompose_constraints r, ?_⟩, ?_⟩
  · cases h <;> rfl
  · intro p hp
    exact (decompose_unique r).unique hp.1 (decompose_constraints r)

end MLDSA.Lemmas.Rounding

#print axioms MLDSA.Lemmas.Rounding.decompose_constraints
#print axioms MLDSA.Lemmas.Rounding.decompose_unique
#print axioms MLDSA.Lemmas.Rounding.useHint_unique
