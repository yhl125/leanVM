import MldsaGkr.Reduction.GadgetLayer.Cube

namespace MldsaGkr.Reduction.GadgetLayer
open Finset Polynomial TerminalDraw
open ProductTreeStep (blend)
noncomputable section
variable {E I : Type*} [Field E] [Fintype I] [CharP E 2] [Fintype E] [DecidableEq E]

def products (w : I → E) (v : I → PairRow E) := ∑ i, w i * (v i).a * (v i).b

def bindPairs (x : E) (l h : I → PairRow E) := fun i => PairRow.bind x (l i) (h i)

def gateValue (κ : E) (v : PositionRow E) := v.w * (κ*v.z + v.x*v.y)

def normCoords {n} (r : Fin n → E) (ms : Fin n → Normal E) := fun i => (ms i).coord (r i)

end
end MldsaGkr.Reduction.GadgetLayer
