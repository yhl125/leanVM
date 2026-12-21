import MldsaGkr.Proof.Protocol.FamilyCore
import MldsaGkr.Reduction.Sets.Gadgets
import MldsaGkr.Verifier.Sets.Gadget

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Reduction GadgetLayer TerminalDraw FixedProjection
open Profiles (Variant)
open Verifier.Sets (Kind params)
open Bridge.Sets (Stack position)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option backward.isDefEq.respectTransparency false

namespace Family
def live : Kind → Nat | .pointwise => 51 | _ => 74
def bfIndex : Kind → Fin 3 | .eight => 1 | .single => 2 | _ => 0

variable {h t : Nat}

open _root_.Gadget.Netlist.Pointwise65 in
def pw65 : Circuit 326 51 :=
  Circuit.input.add layer1 |>.add layer2 |>.add layer3 |>.add layer4
    |>.add layer5 |>.add layer6 |>.add layer7 |>.add layer8 |>.add layer9
    |>.add layer10 |>.add layer11 |>.add layer12 |>.add layer13

open _root_.Gadget.Netlist Pointwise65 in
theorem pw_bits65 (B : Predecessor (High h t) 326) (v : Pack (High h t)) (i : Lane) :
    Pointwise65.eval (Circuit.input.bits B v i) = (List.range 51).map (pw65.bits B v i) := by
  have hp : ∀ L ∈ Pointwise65.circuit.layers, Plain L := by decide +kernel
  have terms : Pointwise65.circuit.terminals = List.range 51 := by decide +kernel
  unfold pw65 Pointwise65.eval _root_.Gadget.Netlist.Circuit.eval
  rw [terms]
  simp (disch := solve | apply hp; delta Pointwise65.circuit; simp) only [add_bits (p := publicBits)]
  rfl


open _root_.Gadget.Netlist.Pointwise87 in
def pw87 : Circuit 418 51 :=
  Circuit.input.add layer1 |>.add layer2 |>.add layer3 |>.add layer4
    |>.add layer5 |>.add layer6 |>.add layer7 |>.add layer8 |>.add layer9
    |>.add layer10 |>.add layer11 |>.add layer12 |>.add layer13 |>.add layer14

open _root_.Gadget.Netlist Pointwise87 in
theorem pw_bits87 (B : Predecessor (High h t) 418) (v : Pack (High h t)) (i : Lane) :
    Pointwise87.eval (Circuit.input.bits B v i) = (List.range 51).map (pw87.bits B v i) := by
  have hp : ∀ L ∈ Pointwise87.circuit.layers, Plain L := by decide +kernel
  have terms : Pointwise87.circuit.terminals = List.range 51 := by decide +kernel
  unfold pw87 Pointwise87.eval _root_.Gadget.Netlist.Circuit.eval
  rw [terms]
  simp (disch := solve | apply hp; delta Pointwise87.circuit; simp) only [add_bits (p := publicBits)]
  rfl



def net (v : Variant) (f : Kind) : Circuit (f.inputs v) (live f) :=
  match f with
  | .pointwise => match v with | .dsa65 => pw65 | .dsa87 => pw87
  | .sixteen | .eight | .single => bfCircuit

end Family
end
end MldsaGkr.Proof.Protocol.Physical
