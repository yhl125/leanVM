module

public import MldsaGkr.Bridge.Gadget.Masks
public import Gadget.Netlist.Butterfly
import Mathlib.Tactic.FinCases

@[expose] public section
namespace MldsaGkr.Bridge.Gadget
open _root_.Gadget.Netlist Butterfly

def maskedForms (bin : Nat) : List Form :=
  Masks.rows.map fun taps =>
    (taps.filter fun t => t.2.testBit bin).map Prod.fst

/-- Gate indices whose public coefficient has bit b set. -/
def selectedTaps (b : Nat) : List Nat → Form → Form
  | c :: cs, i :: is =>
    if c.testBit b then i :: selectedTaps b cs is else selectedTaps b cs is
  | _, _ => []

def strictTaps (p : Public) (g : Gate) : Form :=
  match g.select with
  | none => g.z
  | some (w, b) => selectedTaps b (p w) g.z

def binForms (bin : Nat) : List Form :=
  layer4.gates.map (strictTaps (forwardOrder[bin]?.getD tw1).public)

set_option maxRecDepth 10000
set_option maxHeartbeats 18000000

private def Chunk (start : Nat) : Prop :=
  ∀ b : Fin 17, ∀ k : Fin 5,
    maskedForms (5 * (start + b.val) + k.val) = binForms (5 * (start + b.val) + k.val)

private theorem firstChunk : Chunk 0 := by
  intro b
  fin_cases b <;> as_aux_lemma => decide +kernel

private theorem middleChunk : Chunk 17 := by
  intro b
  fin_cases b <;> as_aux_lemma => decide +kernel

private theorem lastChunk : Chunk 34 := by
  intro b
  fin_cases b <;> as_aux_lemma => decide +kernel

/-- Compare public forms in small blocks to bound peak kernel memory. -/
theorem masks_checked (n : Fin 255) : maskedForms n.val = binForms n.val := by
  have blocks (b : Fin 51) : ∀ k : Fin 5,
      maskedForms (5*b.val + k.val) = binForms (5*b.val + k.val) := by
    by_cases h : b.val < 17
    · simpa only [Nat.zero_add] using firstChunk ⟨b.val, h⟩
    by_cases h' : b.val < 34
    · simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using middleChunk ⟨b.val-17, by lia⟩
    simpa only [Nat.add_sub_of_le (Nat.le_of_not_gt h')] using lastChunk ⟨b.val-34, by lia⟩
  let b : Fin 51 := ⟨n.val / 5, by lia⟩
  let k : Fin 5 := ⟨n.val % 5, Nat.mod_lt _ (by decide)⟩
  simpa only [b, k, Nat.div_add_mod] using blocks b k

end MldsaGkr.Bridge.Gadget
