import MldsaGkr.Reduction.GadgetLayer.Wiring
import MldsaGkr.Reduction.SelectionHandoff

namespace MldsaGkr.Reduction.GadgetLayer
open Finset TerminalDraw SelectionHandoff
noncomputable section
variable {E : Type*} [Field E] {h k : ℕ}

def slotRows (a : Output → E) (B : Rows h k) (μ : Fin 16 → E) (p : Pack E h k)
    (b : Bits 10) (m : Pred) : PairRow E :=
  ⟨slotWeights a m (address 10 b), contract B μ p m (address 10 b)⟩

variable [CharP E 2] [Fintype E] [DecidableEq E]

def selectionStart (a : Output → E) (B : Rows h k) (μ : Fin 16 → E) (p : Pack E h k) :=
  ∑ s, eqSlot p.slot s * ∑ m, slotWeights a m s * contract B μ p m s

end
end MldsaGkr.Reduction.GadgetLayer
