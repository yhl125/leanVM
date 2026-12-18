import MldsaGkr.Reduction.GadgetLayer.Chain
import MldsaGkr.Reduction.GadgetLayer.SelectionNet
import MldsaGkr.Bridge.InnerRelation.Terminals

namespace MldsaGkr.Reduction.GadgetLayer
open TerminalDraw FixedProjection
open _root_.Gadget.Netlist (Layer)
noncomputable section
variable {h t inputs n k : ℕ}

def bounded (width : ℕ) (ts : List ℕ) : List (Fin width) :=
  ts.filterMap fun j => if hj : j < width then some ⟨j,hj⟩ else none

def publicGate (width : ℕ) (g : _root_.Gadget.Netlist.Gate) : Gate width :=
  ⟨bounded width g.z, bounded width g.x, bounded width g.y⟩

def Circuit.add (C : Circuit inputs n) (L : Layer) : Circuit inputs L.width :=
  .fixed C fun j => publicGate n (L.gates[j.val]?.getD default)

def Circuit.bits (C : Circuit inputs n) (B : Predecessor (High h t) inputs)
    (v : Pack (High h t)) (i : Lane) := readRow (C.eval B v i)

private theorem parity_bounded (ts : List ℕ) (B : Predecessor k n) (v : Pack k) (i : Lane) :
    taps (bounded n ts) B v i = _root_.Gadget.Netlist.parity (readRow (B v i)) ts := by
  induction ts with
  | nil => rfl
  | cons j ts ih =>
    by_cases hj : j < n <;> simp [bounded, taps, _root_.Gadget.Netlist.parity, readRow, hj] at ih ⊢ <;>
      rw [ih]

def Plain (L : Layer) : Prop := L.gates.length = L.width ∧ ∀ g ∈ L.gates, g.select = none
instance (L : Layer) : Decidable (Plain L) := by unfold Plain; infer_instance

theorem add_bits (C : Circuit inputs n) (B : Predecessor (High h t) inputs)
    (L : Layer) (ok : Plain L) (p : _root_.Gadget.Netlist.Public) (v : Pack (High h t)) (i : Lane) :
    (C.add L).bits B v i = _root_.Gadget.Netlist.readBits
      (_root_.Gadget.Netlist.runLayer p (C.bits B v i) L) := by
  funext j
  obtain ⟨len, plain⟩ := ok
  by_cases hj : j < L.width
  · have hj' : j < L.gates.length := len ▸ hj
    have hp := plain _ (List.getElem_mem hj')
    simp [Circuit.bits, readRow, Circuit.add, Circuit.eval, output, publicGate, hj, hj',
      _root_.Gadget.Netlist.readBits, _root_.Gadget.Netlist.runLayer, _root_.Gadget.Netlist.Gate.eval,
      hp, parity_bounded]
  · simp [Circuit.bits, readRow, hj, _root_.Gadget.Netlist.readBits, _root_.Gadget.Netlist.runLayer,
      len]

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem select_bits (C : Circuit inputs 227) (B : Predecessor (High h t) inputs)
    (v : Pack (High h t)) (i : Lane) :
    let s := ((packedIndex h t).symm v).2.1
    C.select.bits B v i = _root_.Gadget.Netlist.readBits (_root_.Gadget.Netlist.runLayer
      (_root_.Gadget.Netlist.Butterfly.publicTwiddle false s).public (C.bits B v i)
      _root_.Gadget.Netlist.Butterfly.layer4) := by
  intro s
  funext j
  by_cases hj : j < 234
  · simpa only [Circuit.bits, readRow, hj, dite_true, Circuit.eval, fourth, formAt] using
      strict_fourth s (C.bits B v i) j
  · have len : _root_.Gadget.Netlist.Butterfly.layer4.gates.length = 234 := by decide
    simp [Circuit.bits, readRow, hj, _root_.Gadget.Netlist.readBits, _root_.Gadget.Netlist.runLayer,
      List.getElem?_eq_none (by lia : _root_.Gadget.Netlist.Butterfly.layer4.gates.length ≤ j)]

open _root_.Gadget.Netlist.Butterfly in
def bfCircuit : Circuit 119 74 :=
  Circuit.input.add layer1 |>.add layer2 |>.add layer3 |>.select
    |>.add layer5 |>.add layer6 |>.add layer7 |>.add layer8 |>.add layer9

open _root_.Gadget.Netlist.Pointwise in
def pwCircuit : Circuit 280 51 :=
  Circuit.input.add layer1 |>.add layer2 |>.add layer3 |>.add layer4 |>.add layer5
    |>.add layer6 |>.add layer7 |>.add layer8 |>.add layer9 |>.add layer10
    |>.add layer11 |>.add layer12 |>.add layer13


set_option backward.isDefEq.respectTransparency false

open _root_.Gadget.Netlist Butterfly in
theorem bf_bits (B : Predecessor (High h t) 119) (v : Pack (High h t)) (i : Lane) :
    let s := ((packedIndex h t).symm v).2.1
    Butterfly.eval false s (Circuit.input.bits B v i) = (List.range 74).map (bfCircuit.bits B v i) := by
  intro s
  have hp : ∀ L ∈ [layer1,layer2,layer3,layer5,layer6,layer7,layer8,layer9], Plain L := by decide +kernel
  have terms : Butterfly.circuit.terminals = List.range 74 := by decide +kernel
  unfold bfCircuit Butterfly.eval _root_.Gadget.Netlist.Circuit.eval
  rw [terms]
  simp (disch := solve | apply hp; simp) only [add_bits (p := (publicTwiddle false s).public),
    select_bits]
  rfl

open _root_.Gadget.Netlist Pointwise in
theorem pw_bits (B : Predecessor (High h t) 280) (v : Pack (High h t)) (i : Lane) :
    Pointwise.eval (Circuit.input.bits B v i) = (List.range 51).map (pwCircuit.bits B v i) := by
  have hp : ∀ L ∈ Pointwise.circuit.layers, Plain L := by decide +kernel
  have terms : Pointwise.circuit.terminals = List.range 51 := by decide +kernel
  unfold pwCircuit Pointwise.eval _root_.Gadget.Netlist.Circuit.eval
  rw [terms]
  simp (disch := solve | apply hp; simp [Pointwise.circuit]) only [add_bits (p := publicBits)]
  rfl

end
end MldsaGkr.Reduction.GadgetLayer
