import MldsaGkr.Proof.Protocol.NativeLayers
import MldsaGkr.Proof.Protocol.Physical.LayerChain
import MldsaGkr.Proof.Protocol.Physical.FamilyNet

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Parameters

open Verifier.Sets (Kind)
open Profiles (Variant)

namespace Family

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

theorem stage_width (v : Variant) (f : Kind) :
    ((f.layers v).getLast?.getD []).length = live f := by cases v <;> cases f <;> decide +kernel

private def taps (g : _root_.Gadget.Netlist.Gate) := (g.z,g.x,g.y)

private theorem bounded_map (n : Nat) (xs : List Nat) (h : xs.all (fun i => i < n)) :
    (bounded n xs).map Fin.val = xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    simpa [bounded,h.1] using congrArg (i :: ·) (ih h.2)

private def ok (n : Nat) (l : _root_.Gadget.Netlist.Layer) : Bool :=
  (l.gates.length == l.width) && l.gates.all (fun g =>
    g.z.all (fun i => i < n) && g.x.all (fun i => i < n) && g.y.all (fun i => i < n))

private theorem code_add {inputs n} (prior : Circuit inputs n) (l : _root_.Gadget.Netlist.Layer)
    (hl : ok n l) : layerCode (prior.add l) = (n,some (l.gates.map taps)) :: layerCode prior := by
  simp only [ok,Bool.and_eq_true,beq_iff_eq] at hl
  change (_,some ((List.ofFn _).map wireGate)) :: _ = _
  congr 2
  apply congrArg some
  apply List.ext_getElem
  · simp only [List.length_map,List.length_ofFn,hl.1]
  · intro i hi hj
    have lt : i < l.gates.length := by simpa only [List.length_map] using hj
    have ht := List.all_eq_true.mp hl.2 l.gates[i] (List.getElem_mem lt)
    obtain ⟨⟨hz,hx⟩,hy⟩ := (by simpa only [Bool.and_eq_true] using ht :
      (_ ∧ _) ∧ _)
    simp only [List.getElem_map,List.getElem_ofFn,List.getElem?_eq_getElem lt,Option.getD_some,
      wireGate,publicGate,taps,bounded_map n _ hz,bounded_map n _ hx,bounded_map n _ hy]

private theorem schedule65 :
    nativeLayers .pw 326 Verifier.Sets.Data.Dsa65.pointwise = layerCode pw65 := by
  unfold pw65
  simp (disch := decide +kernel) only [code_add,layerCode]
  decide +kernel

private theorem schedule87 :
    nativeLayers .pw 418 Verifier.Sets.Data.Dsa87.pointwise = layerCode pw87 := by
  unfold pw87
  simp (disch := decide +kernel) only [code_add,layerCode]
  decide +kernel


theorem native_layers (v : Variant) (f : Kind) :
    nativeLayers f.family (f.inputs v) (f.layers v) = layerCode (net v f) := by
  cases f
  · exact Protocol.native_layers .eightButterflies
  · exact Protocol.native_layers .eightButterflies
  · exact Protocol.native_layers .eightButterflies
  · cases v
    · exact schedule65
    · exact schedule87

end Family
end MldsaGkr.Proof.Protocol.Physical
