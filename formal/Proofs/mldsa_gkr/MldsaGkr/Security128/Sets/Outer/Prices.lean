import MldsaGkr.Security128.Outer.Prices

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM.Parameters LeanVM.Protocol.Compile
open MldsaGkr.Security128.Outer
open scoped ENNReal

/-- Fifteen stack logs and four rates. The image log is a different parameter. -/
theorem target :
    (∀ μ R, Whir.Admissible μ R ↔ 16 ≤ μ ∧ μ ≤ 30 ∧ 1 ≤ R ∧ R ≤ 4) ∧
    (Whir.maxLogStack + 1 - Whir.minLogStack) * 4 = 60 ∧ securityBits = 128 ∧
    units = 15959808721184167654 ∧ cap ≤ 7 * (2 : ℝ≥0∞)⁻¹ ^ 131 ∧
    cap ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 :=
  ⟨fun _ _ => Iff.rfl,rfl,rfl,rfl,cap_le,cap_msg⟩

theorem prices {μ R : ℕ} (h : Whir.Admissible μ R) :
    shapeOK μ R = true ∧
    LeanVM.Protocol.Whir.Params.chainChecks μ (certsOf μ R) ((Whir.ladder μ R).getD []) = true ∧
    listMax₀ μ R ≤ 254 :=
  ⟨shapeOK_all μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h,
    stock_checks μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h⟩

end MldsaGkr.Security128.Sets.Outer
