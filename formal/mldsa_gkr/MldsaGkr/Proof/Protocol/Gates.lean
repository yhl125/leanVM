import MldsaGkr.Verifier.Gadget
import MldsaGkr.Reduction.GadgetLayer

namespace MldsaGkr.Proof.Protocol

variable {α : Type}
open MldsaGkr.Verifier
open _root_.Gadget.Netlist

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem selection_slots : Data.slotOrder = Butterfly.forwardSlots.toList := by decide +kernel

private def rowTaps := MldsaGkr.Bridge.Gadget.Masks.rows.zipIdx.flatMap fun (row,j) =>
  row.map fun (i,m) => (j,i,m)

private def columnTaps := Data.fixed.map (fun (j,i) => (j,i,2^255-1)) ++
  Data.selectionColumns.flatMap fun (m,ts) => ts.map fun (j,i) => (j,i,m)

private def radix (key : α → Nat) : Nat → List α → List α
  | 0, xs => xs
  | n+1, xs =>
    let ys := radix key n xs
    let high := fun x => (key x).testBit n
    ys.filter high ++ ys.filter (fun x => !high x)

private theorem radix_perm (key : α → Nat) (n : Nat) (xs : List α) :
    (radix key n xs).Perm xs := by
  induction n with
  | zero => rfl
  | succ n ih => exact (List.filter_append_perm _ _).trans ih

/-- Both layouts count the same occurrences, including repeated taps. -/
theorem selection_taps : rowTaps.Perm columnTaps := by
  let key := fun (x : Nat × Nat × Nat) => 256*x.1+x.2.1
  have cert : radix key 16 rowTaps = radix key 16 columnTaps := by decide +kernel
  calc
    rowTaps.Perm (radix key 16 rowTaps) := (radix_perm ..).symm
    _ = radix key 16 columnTaps := cert
    (radix key 16 columnTaps).Perm columnTaps := radix_perm ..
  
end MldsaGkr.Proof.Protocol
