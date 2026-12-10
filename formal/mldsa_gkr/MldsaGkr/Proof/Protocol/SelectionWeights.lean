import MldsaGkr.Proof.Protocol.Scatter
import MldsaGkr.Proof.Protocol.MaskSum
namespace MldsaGkr.Proof.Protocol

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Reduction SelectionHandoff
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open Finset
noncomputable section
set_option maxRecDepth 10000

private def wireBins (u : Point E) :=
  ((Data.slotOrder.zip (eqKernel (List.ofFn u))).foldl
    (fun (a : Array E) (t : Nat × E) => a.modify t.1 (· + t.2)) (Array.replicate 256 0))

private theorem wireBins_list (u : Point E) : (wireBins u).toList = List.ofFn (bins u) := by
  refine extArray (wireBins u) _ ?_ (selection_bins u)
  rw [wireBins,scatter_size Prod.fst Prod.snd,Array.size_replicate]

private theorem sumOptions (xs : List α) (pred : α → Bool) (f : α → E) :
    (xs.filterMap (fun x => if pred x then some (f x) else none)).sum =
      (xs.map fun x => if pred x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : pred x <;> simp [h,ih]


/-- The native loop over the public bins evaluates each mask with the selection matrix's tap weight. -/
theorem selection_mask (u : Point E) (mask : Nat) :
    sumE ((wireBins u).toList.zipIdx.filterMap (fun (v,j) =>
      if mask.testBit j then some v else none)) = tapWeight u mask := by
  rw [wireBins_list,LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]
  rw [indexed]
  change ((List.ofFn _).filterMap (fun (q : E × Nat) => if mask.testBit q.2 then some q.1 else none)).sum = _
  rw [sumOptions _ (fun q => mask.testBit q.2) Prod.fst,List.map_ofFn,List.sum_ofFn]
  exact masked u mask


private def add (a : Nat → E) (arr : Array E) (ts : List (Nat × Nat)) (c : E) :=
  ts.foldl (fun v (j,i) => v.modify i (· + c*a j)) arr

private def cols (a : Nat → E) (coeff : Nat → E) (arr : Array E)
    (ts : List (Nat × List (Nat × Nat))) :=
  ts.foldl (fun v (mask,taps) => add a v taps (coeff mask)) arr

def selectionArray (a : Nat → E) (u : Point E) :=
  cols a (fun mask => sumE ((wireBins u).toList.zipIdx.filterMap fun (v,j) =>
    if mask.testBit j then some v else none))
    (add a (Array.replicate 227 0) Data.fixed 1) Data.selectionColumns

private theorem add_size (a : Nat → E) (arr : Array E) (ts : List (Nat × Nat)) (c : E) :
    (add a arr ts c).size = arr.size := by
  exact scatter_size Prod.snd (fun t => c*a t.1) ts arr

private theorem add_get (a : Nat → E) (arr : Array E) (ts : List (Nat × Nat)) (c : E)
    (k : Nat) (hk : k < arr.size) : (add a arr ts c).getD k 0 = arr.getD k 0 +
      (ts.map (fun t => if t.2 = k then c*a t.1 else 0)).sum :=
  scatter_sum Prod.snd (fun t => c*a t.1) ts arr k hk

private theorem cols_size (a : Nat → E) (coeff : Nat → E) (arr : Array E) (ts) :
    (cols a coeff arr ts).size = arr.size := by
  induction ts generalizing arr with
  | nil => rfl
  | cons t ts ih => exact (ih _).trans (add_size ..)

private theorem cols_get (a : Nat → E) (coeff : Nat → E) (arr : Array E) (ts)
    (k : Nat) (hk : k < arr.size) : (cols a coeff arr ts).getD k 0 = arr.getD k 0 +
      (ts.flatMap fun (m,ps) => ps.map fun (j,i) => if i = k then coeff m * a j else 0).sum := by
  induction ts generalizing arr with
  | nil => simp [cols]
  | cons t ts ih =>
    obtain ⟨m,ps⟩ := t
    change (cols a coeff (add a arr ps (coeff m)) ts).getD k 0 = _
    rw [ih _ (by simpa only [add_size] using hk),add_get _ _ _ _ _ hk]
    simp [List.flatMap_cons,add_assoc]

local macro "rowsOfTaps" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.Gates `MldsaGkr.Proof.Protocol.rowTaps))

private theorem rows_sum (a : Output → E) (u : Point E) (m : Pred) :
    let weight (v : Nat × Nat × Nat) := if v.2.1 = m.val then tapWeight u v.2.2 *
      (List.ofFn a).getD v.1 0 else 0
    ((rowsOfTaps).map weight).sum = publicWeights a u m := by
  let rows := MldsaGkr.Bridge.Gadget.Masks.rows
  let arr (j : Output) := rowTaps j
  have len : rows.length = 234 := by decide +kernel
  have eq : rows = List.ofFn arr := by
    apply List.ext_getElem (by simp only [List.length_ofFn,len])
    intro i hi _
    simp only [List.getElem_ofFn,arr,rowTaps]
    change _ = (rows[i]?).getD []
    rw [List.getElem?_eq_getElem hi]
    rfl
  change ((rows.zipIdx.flatMap _).map _).sum = _
  rw [eq,indexed,List.map_flatMap,List.flatMap_def]
  simp only [List.sum_flatten, List.map_ofFn, List.sum_ofFn, publicWeights]
  apply sum_congr rfl
  intro j _
  simp only [Function.comp_apply,List.map_map,scatter,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨i,v⟩ _
  change (if i = m.val then tapWeight u v * (List.ofFn a).getD j.val 0 else 0) =
    a j * (if i = m.val then tapWeight u v else 0)
  rw [read_ofFn,mul_ite,mul_zero,mul_comm]

/-- Reading the predecessor weights returned by selection reproduces the physical transpose. -/
theorem selection_weights (a : Output → E) (u : Point E) :
    (selectionArray ((List.ofFn a).getD · 0) u).toList = List.ofFn (publicWeights a u) := by
  let vals := fun i => (List.ofFn a).getD i 0
  let weight := fun (j i mask : Nat) => tapWeight u mask * vals j
  have sm : (selectionArray vals u).size = 227 := by rw [selectionArray,cols_size,add_size,Array.size_replicate]
  apply extArray _ _ sm
  intro m
  let k := m.val
  change (selectionArray vals u).getD k 0 = _
  ·
    rw [selectionArray,show (fun mask => sumE ((wireBins u).toList.zipIdx.filterMap fun (v,j) =>
      if mask.testBit j then some v else none)) = tapWeight u from funext (selection_mask u)]
    rw [cols_get _ _ _ _ _ (by simpa only [add_size,Array.size_replicate] using m.isLt),
      add_get _ _ _ _ _ (by simpa only [Array.size_replicate] using m.isLt)]
    have e := (selection_taps.map (fun q => if q.2.1 = k then weight q.1 k q.2.2 else 0)).sum_eq
    rw [←rows_sum]
    change _ = ((rowsOfTaps).map _).sum
    rw [e]
    change _ = ((Data.fixed.map _ ++ Data.selectionColumns.flatMap _).map _).sum
    simp only [List.map_append,List.map_flatMap,List.map_map,List.sum_append]
    simp [weight,SelectionHandoff.tapWeight,SelectionHandoff.relayMask,Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by simp only [Array.size_replicate]; exact m.isLt :
        k < (Array.replicate 227 (0:E)).size),Function.comp_def]

end
end MldsaGkr.Proof.Protocol
