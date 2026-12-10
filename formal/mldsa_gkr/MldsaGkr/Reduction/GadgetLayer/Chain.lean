import MldsaGkr.Reduction.GadgetLayer.Fixed
import MldsaGkr.Reduction.GadgetLayer.Layout
import Gadget.Netlist.PointwiseData

namespace MldsaGkr.Reduction.GadgetLayer
open TerminalDraw FixedProjection
noncomputable section
variable {h t inputs n : ℕ} {E : Type*} [Field E] [CharP E 2] [Fintype E] [DecidableEq E]

/-- The type of each edge records both widths. BF selection fits only 227 to 234. -/
inductive Circuit (inputs : ℕ) : ℕ → Type
  | input : Circuit inputs inputs
  | fixed {prev live} (prior : Circuit inputs prev) (L : Fin live → Gate prev) : Circuit inputs live
  | select (prior : Circuit inputs 227) : Circuit inputs 234

def Circuit.eval (B : Predecessor (High h t) inputs) :
    {n : ℕ} → Circuit inputs n → Predecessor (High h t) n
  | _, .input => B
  | _, .fixed prev L => fun v i j => output (L j) (prev.eval B) v i
  | _, .select prev => fourth (prev.eval B)

end
end MldsaGkr.Reduction.GadgetLayer
