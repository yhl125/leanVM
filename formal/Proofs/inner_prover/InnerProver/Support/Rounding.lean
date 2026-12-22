module

public import MLDSA.Lemmas.Rounding
public import InnerProver.Support.Params
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.SplitIfs

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec

-- FIPS 204 Table 1, Algorithms 36.2 and 40.1.
theorem rounding_sizes (p : Params) (hp : p.Admissible) :
    (p.γ₂ = 95232 ∧ p.m = 44) ∨ (p.γ₂ = 261888 ∧ p.m = 16) := by
  rcases hp.1 with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- Algorithm 36.1–8. The lower endpoint occurs only in class zero. -/
def constraintsFor (p : Params) (r : Zq) (v : Int × Int) : Prop :=
  (r.val : Int) = (v.1 * (2 * (p.γ₂ : Int)) + v.2) % (q : Int) ∧
  0 ≤ v.1 ∧ v.1 < (p.m : Int) ∧
  -(p.γ₂ : Int) ≤ v.2 ∧ v.2 ≤ (p.γ₂ : Int) ∧
  (v.2 = -(p.γ₂ : Int) → v.1 = 0)

-- Algorithm 36.1–8.
theorem decompose_constraints (p : Params) (hp : p.Admissible) (r : Zq) :
    constraintsFor p r (p.Decompose r) := by
  let : NeZero q := ⟨by decide⟩
  have hx : (r.val : Int) < 8380417 := by
    have h := ZMod.val_lt r
    change r.val < 8380417 at h
    omega
  have hn : 0 ≤ (r.val : Int) := Int.natCast_nonneg _
  unfold constraintsFor Params.Decompose centeredMod
  generalize (r.val : Int) = x at *
  rcases rounding_sizes p hp with ⟨hg, hm⟩ | ⟨hg, hm⟩ <;>
    norm_num [q, hg, hm] <;> split_ifs <;> simp_all <;> lia

-- Algorithm 40.1–5.
theorem useHint_range (p : Params) (hp : p.Admissible) (h : Bool) (r : Zq) :
    0 ≤ p.UseHint h r ∧ p.UseHint h r < (p.m : Int) := by
  have hd := (decompose_constraints p hp r).2
  have hm : 0 < (p.m : Int) := by
    rcases rounding_sizes p hp with ⟨_, hm⟩ | ⟨_, hm⟩ <;> omega
  cases h
  · exact ⟨hd.1, hd.2.1⟩
  · simp only [Params.UseHint, ↓reduceIte]
    split <;> exact ⟨Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm⟩

end MLDSA.Lemmas.Parametric
