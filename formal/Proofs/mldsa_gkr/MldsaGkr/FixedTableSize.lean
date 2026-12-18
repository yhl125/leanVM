import MldsaGkr.Relation
import MldsaGkr.Ledger
import MldsaGkr.Size

/-! Size and depth checks for the fixed-table verifier, its FIPS relation and its soundness margin. -/

namespace MldsaGkr
open Bridge Bridge.Records Bridge.StatementTree Bridge.BatchConclusion
open scoped ENNReal

/-- The fixed-table verifier also checks the depth supplied in its header. -/
def validSize (n p : Nat) : Bool :=
  1 ≤ n && n ≤ 4096 && p == (max 16 n.nextPowerOfTwo).log2

theorem validSize_iff (n p : Nat) :
    validSize n p = true ↔ (1 ≤ n ∧ n ≤ 4096) ∧ p = depth n := by
  simp only [validSize, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, depth]

def deployedGood (n p : Nat) (d g) := validSize n p = true ∧ Good n d g

noncomputable def deployedBound (n p : Nat) (b : ℝ≥0∞) : ℝ≥0∞ :=
  if validSize n p then b else 0

theorem deployed_relation_fips_every_n (n : Nat) (hn : 1 ≤ n) (p : Nat)
    (rows : Fin n → Record) {g : Stack (2 ^ depth n)} (hg : deployedGood n p (digestOf n rows) g) :
    (DecodedInternalAll n g ∧ digestDecoded n g = digestOf n rows) ∧
    (PublicMatchesAndVerifies n rows g ∨ StatementPathCollision n rows g) :=
  relation_fips_every_n n hn rows hg.2

theorem deployed_sharp_margin_every_n (n : Nat) (hn : 1 ≤ n) (p : Nat) :
    let s := generated p
    deployedBound n p (ε s s.ℓ₀) ≤ 2⁻¹ ^ 128 := by
  by_cases ok : validSize n p = true
  · obtain ⟨⟨_, hi⟩, rfl⟩ := (validSize_iff n p).mp ok
    have cap : depth n ≤ 12 := (depth_le_iff n 12).mpr ⟨by decide, hi⟩
    exact (ite_eq_left ok).le.trans (sharp_margin n hn (by lia) _ (profile n hn (by lia)).property)
  · simp [deployedBound, ok]

end MldsaGkr
