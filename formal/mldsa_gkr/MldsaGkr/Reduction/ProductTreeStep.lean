import MldsaGkr.Reduction.ProductTreeStep.Round
import MldsaGkr.Reduction.ProductTreeStep.Root

namespace MldsaGkr.Reduction.ProductTreeStep
noncomputable section
variable {E : Type*} [Field E]

variable [CharP E 2]

variable [Fintype E] [DecidableEq E]

omit [CharP E 2] [Fintype E] [DecidableEq E] in
theorem incorrect_child {s v₀ v₁ a b : E} (wrong : s ≠ a*b) (pass : s = v₀*v₁) :
    v₀ ≠ a ∨ v₁ ≠ b := by
  by_contra! both
  exact wrong (by simpa [both.1, both.2] using pass)

end
end MldsaGkr.Reduction.ProductTreeStep
