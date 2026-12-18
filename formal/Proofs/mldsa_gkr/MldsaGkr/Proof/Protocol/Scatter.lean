import MldsaGkr.Proof.Protocol.Gates
import MldsaGkr.Proof.Protocol.Slices

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 350000

theorem read_ofFn {n : Nat} (f : Fin n → E) (i : Fin n) :
    (List.ofFn f).getD i.val 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt)]
  exact List.getElem_ofFn ..

theorem indexed {α : Type} {n : Nat} (f : Fin n → α) :
    (List.ofFn f).zipIdx = List.ofFn (fun i => (f i,i.val)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.length_zipIdx, List.length_ofFn] at hi hj
    simp [List.getElem_zipIdx]

theorem extArray {n : Nat} (arr : Array E) (f : Fin n → E) (h : arr.size = n)
    (get : ∀ i : Fin n, arr.getD i 0 = f i) : arr.toList = List.ofFn f := by
  apply List.ext_getElem (by simp only [Array.length_toList,List.length_ofFn,h])
  intro i hi hj
  have hb : i < n := by simpa only [List.length_ofFn] using hj
  simpa only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (h ▸ hb : i < arr.size),
    Option.getD_some,Array.getElem_toList,List.getElem_ofFn] using get ⟨i,hb⟩

theorem scatter_size {α : Type} (idx : α → Nat) (value : α → E) (ts : List α) (a : Array E) :
    (ts.foldl (fun v x => v.modify (idx x) (· + value x)) a).size = a.size := by
  induction ts generalizing a with
  | nil => rfl
  | cons x ts ih => exact (ih _).trans Array.size_modify

private theorem array_get (a : Array E) {i j : Nat} (w : E) (hi : i < a.size) :
    (a.modify j (· + w)).getD i 0 = a.getD i 0 + (if j = i then w else 0) := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi :
    i < (a.modify j (·+w)).size), Array.getElem?_eq_getElem hi, Option.getD_some, Array.getElem_modify]
  split <;> simp

/-- A scatter at an out-of-range address contributes to no live lane. -/
theorem scatter_sum {α : Type} (idx : α → Nat) (value : α → E) (xs : List α) (a : Array E)
    (i : Nat) (hi : i < a.size) :
    (xs.foldl (fun acc x => acc.modify (idx x) (· + value x)) a).getD i 0 =
      a.getD i 0 + (xs.map fun x => if idx x = i then value x else 0).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    rw [ih _ (by simpa using hi),array_get a _ hi,add_assoc]

theorem kernel_ofFn {k : Nat} (x : Fin k → E) :
    eqKernel (List.ofFn x) = List.ofFn (fun i : Fin (2^k) =>
      TerminalDraw.weight x ((TerminalDraw.address k).symm i)) := by
  apply List.ext_getElem
  · simp [eqKernel_length]
  · intro i hi hj
    rw [← List.getD_eq_getElem _ 0 hi, eqKernel_getD, List.length_ofFn,
      ite_eq_left (by simpa only [List.length_ofFn] using hj), List.getElem_ofFn, weight_eqAt,
      Equiv.apply_symm_apply]

private theorem slot_order : Data.slotOrder = List.ofFn (fun s : SelectionHandoff.Slot =>
    MldsaGkr.Bridge.Gadget.orderIndex s) := by
  rw [selection_slots]
  apply List.ext_getElem
  · decide
  · intro i hi hj
    simp only [List.getElem_ofFn, MldsaGkr.Bridge.Gadget.orderIndex, Array.getElem_toList,
      Array.getElem?_eq_getElem (by simpa only [Array.length_toList] using hi), Option.getD_some]

/-- The selection layer sends all 1,024 equality weights to the selection matrix's 256 order bins. -/
theorem selection_bins (u : SelectionHandoff.Point E) (i : Fin 256) :
    (((Data.slotOrder.zip (eqKernel (List.ofFn u))).foldl
      (fun (a : Array E) (t : Nat × E) => a.modify t.1 (· + t.2)) (Array.replicate 256 0)).getD i 0) =
      SelectionHandoff.bins u i := by
  rw [scatter_sum Prod.fst Prod.snd _ _ i (by simp), slot_order, kernel_ofFn]
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp :
    i.val < (Array.replicate 256 (0:E)).size), Array.getElem_replicate, Option.getD_some, zero_add]
  have pack {k : Nat} (a : Fin k → Nat) (b : Fin k → E) :
      (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun s => (a s,b s)) := by
    apply List.ext_getElem <;> simp
  rw [pack, List.map_ofFn, List.sum_ofFn, SelectionHandoff.bins]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply, SelectionHandoff.eqSlot, SelectionHandoff.binIndex, Fin.ext_iff]

end
end MldsaGkr.Proof.Protocol

