module
public import MldsaGkr.Bridge.Gadget.Selection
import all MldsaGkr.Bridge.Gadget.Selection

public section
namespace MldsaGkr.Reduction.GadgetLayer
open MldsaGkr.Bridge.Gadget Gadget.Netlist Gadget.Netlist.Butterfly

/-- Read a strict fourth-layer wire using the same bin as the selection matrix's coefficient. -/
theorem strict_fourth (s : Fin 1024) (v : Bits) (j : ℕ) :
    parity v (((binForms (orderIndex s))[j]?).getD []) =
      readBits (runLayer (publicTwiddle false s).public v layer4) j := by
  rw [← eval_linear_layer]
  change parity v (((binForms (orderIndex s))[j]?).getD []) =
    ((((binForms (orderIndex s)).map (parity v)).toArray)[j]?).getD false
  simp only [List.getElem?_toArray, List.getElem?_map]
  cases (binForms (orderIndex s))[j]? <;> rfl

end MldsaGkr.Reduction.GadgetLayer
