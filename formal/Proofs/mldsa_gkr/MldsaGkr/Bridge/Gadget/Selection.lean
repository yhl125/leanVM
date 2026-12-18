module

public import MldsaGkr.Bridge.Gadget.Routing

@[expose] public section
namespace MldsaGkr.Bridge.Gadget
open _root_.Gadget.Netlist Butterfly

/-- ten slot coordinates are ordinal bits followed by stage bits. -/
def orderIndex (θ : Fin 1024) : Nat := (forwardSlots[θ.val]?).getD 0

/-- Evaluate the actual terminal list, inserting the mask matrix between layers 3 and 5. -/
def maskedEval (θ : Fin 1024) (u : Bits) : List Bool :=
  let p := (publicTwiddle false θ).public
  let v := runLayers p u [layer1, layer2, layer3]
  let fourth := ((maskedForms (orderIndex θ)).map (parity v)).toArray
  circuit.terminals.map (runLayers p (readBits fourth) [layer5, layer6, layer7, layer8, layer9])

private theorem parity_selected (b : Nat) (v : Bits) (cs : List Nat) (zs : Form) :
    parity v (selectedTaps b cs zs) = (selectedWord cs (zs.map v)).testBit b := by
  rw [selectedWord_bit]
  induction cs generalizing zs with
  | nil => rfl
  | cons c cs ih =>
    cases zs with
    | nil => rfl
    | cons i zs =>
      cases hb : c.testBit b <;>
        simp [selectedTaps, hb, parity] <;> exact ih zs

private theorem linear_eval (p : Public) (v : Bits) (g : Gate) (linear : g.x = []) :
    parity v (strictTaps p g) = g.eval p v := by
  simp only [Gate.eval, linear, parity, List.foldr_nil, Bool.false_and, Bool.xor_false]
  cases hs : g.select with
  | none => simp [strictTaps, hs]
  | some wb => simpa only [strictTaps, hs, parity] using parity_selected wb.2 v (p wb.1) g.z

set_option maxRecDepth 10000

private theorem linear_fourth : ∀ g ∈ layer4.gates, g.x = [] := by decide +kernel

private theorem order_bound (θ : Fin 1024) : orderIndex θ < 255 := by
  have size : forwardSlots.size = 1024 := by decide +kernel
  have bounds : forwardSlots.toList.all (· < 255) = true := by decide +kernel
  have hi : θ.val < forwardSlots.size := size.symm ▸ θ.isLt
  simpa only [orderIndex, getElem?_pos forwardSlots θ.val hi, Option.getD_some] using
    of_decide_eq_true (List.all_eq_true.mp bounds _ (Array.mem_def.mp (Array.getElem_mem hi)))

private theorem eval_linear_layer (pub : Public) (v : Bits) :
    (((layer4.gates.map (strictTaps pub)).map (parity v)).toArray) = runLayer pub v layer4 := by
  apply congrArg List.toArray
  simp only [List.map_map]
  apply List.map_congr_left
  intro g hg
  exact linear_eval pub v g (linear_fourth g hg)

private theorem fourth_eq (θ : Fin 1024) (v : Bits) :
    ((maskedForms (orderIndex θ)).map (parity v)).toArray =
      runLayer (publicTwiddle false θ).public v layer4 := by
  have eq := masks_checked ⟨orderIndex θ, order_bound θ⟩
  exact (congrArg (fun fs : List Form => (fs.map (parity v)).toArray) eq).trans
    (eval_linear_layer (publicTwiddle false θ).public v)

theorem masked_terminals (θ : Fin 1024) (u : Bits) :
    maskedEval θ u = Butterfly.eval false θ u := by
  have layers : circuit.layers = [layer1, layer2, layer3, layer4, layer5,
      layer6, layer7, layer8, layer9] := rfl
  simp only [maskedEval, fourth_eq, Butterfly.eval, Circuit.eval, layers, runLayers]

end MldsaGkr.Bridge.Gadget
