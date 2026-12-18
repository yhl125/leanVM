import MldsaGkr.Proof.Protocol.LayerChain

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Parameters

def stage (f : TerminalDraw.Family) : Verifier.Family := match f with
  | .eightButterflies => .eightButterflies | .fourButterflies => .fourButterflies | .oneButterfly => .oneButterfly | .pw => .pw

def stageLayers (f : TerminalDraw.Family) :=
  match f with | .eightButterflies | .fourButterflies | .oneButterfly => Data.butterfly | .pw => Data.pointwise

def nativeLayers (f : Verifier.Family) (inputs : Nat) (layers : List (List GateTaps)) : List LayerOp :=
  let widths := inputs :: layers.map List.length
  layers.zipIdx.reverse.map fun (layer,i) =>
    (widths.getD i 0, if f != .pw && i == 3 then none else some layer)

theorem step_eq_native (f : Verifier.Family) (p inputs : Nat) (layers : List (List GateTaps)) (ini : GadgetClaim) :
    ((nativeLayers f inputs layers).foldlM (layerStep p) ini) =
      layers.zipIdx.reverse.foldlM (fun c (layer,i) =>
        let prev := (inputs :: layers.map List.length).getD i 0
        if f != .pw && i == 3 then selectionLayer p prev c else fixedLayer prev layer c) ini := by
  rw [nativeLayers,List.foldlM_map]
  congr 1
  funext c q
  obtain ⟨l,i⟩ := q
  simp only
  split <;> rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

private instance : DecidableEq GateTaps := inferInstanceAs (DecidableEq (List Nat × List Nat × List Nat))

theorem stage_width (f : TerminalDraw.Family) :
    ((stageLayers f).getLast?.getD []).length = f.live := by cases f <;> decide +kernel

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

private theorem bfSchedule :
    nativeLayers .eightButterflies 119 Data.butterfly = layerCode bfCircuit := by
  unfold bfCircuit
  simp (disch := decide +kernel) only [code_add,layerCode]
  decide +kernel

private theorem pwSchedule :
    nativeLayers .pw 280 Data.pointwise = layerCode pwCircuit := by
  unfold pwCircuit
  simp (disch := decide +kernel) only [code_add,layerCode]
  decide +kernel

theorem native_layers (f : TerminalDraw.Family) :
    nativeLayers (stage f) (inputWidth f) (stageLayers f) = layerCode (net f) := by
  cases f
  · exact bfSchedule
  · exact bfSchedule
  · exact bfSchedule
  · exact pwSchedule

end MldsaGkr.Proof.Protocol
