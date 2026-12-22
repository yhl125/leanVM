import InnerProver.Fixed.Layer

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open MldsaGkr.Verifier (GadgetClaim selectionLayer)
open SelectionHandoff (Output Pred Slot Point)
open Finset

variable {h t : Nat}

/-- The intervening selection edge has a different point update. Cache the
forms per slot, outside the loops over the predecessor and output columns. -/
def slotTable (B : Predecessor (High h t) 227) (a : Output → E) (μ : Lane → E)
    (pt : SelectionHandoff.Pack E h t) : Cache (Bits 10 → Pred → PairRow E) :=
  let A := Vector.ofFn fun s : Slot =>
    let forms := (Bridge.Gadget.binForms (Bridge.Gadget.orderIndex s)).toArray
    Vector.ofFn fun m : Pred => ∑ j : Output, if ((forms.getD j.val []).count m.val) % 2 = 1 then a j else 0
  let tab := Vector.ofFn fun s => Vector.ofFn fun m =>
    (⟨(A.get s).get m, SelectionHandoff.contract (rows B) μ pt m s⟩ : PairRow E)
  ⟨fun b => (tab.get (address _ b)).get⟩

theorem slotTable_eq (B : Predecessor (High h t) 227) (a : Output → E) (μ : Lane → E)
    (pt : SelectionHandoff.Pack E h t) :
    (slotTable B a μ pt).read = slotRows a (rows B) μ pt := by
  have parity (u : Nat) (x : E) : (if u % 2 = 1 then x else 0) = x * (↑(u % 2) : E) := by
    rcases Nat.mod_two_eq_zero_or_one u with he|he <;> simp [he]
  funext b m
  simp only [slotTable, Vector.get_ofFn, List.getD_toArray, parity, slotRows,
    SelectionHandoff.slotWeights, SelectionHandoff.coefficient, List.getD_eq_getElem?_getD]

def slots (B : Predecessor (High h t) 227) (c : GadgetClaim) : Script GadgetClaim := do
  let pt := segments (h := h) (t := t) (vector c.point).read
  let v := (slotTable B (vector c.weights).read (vector c.mu).read pt).read
  let (u, row) ← phase bindPairs store (pairMsg (fun _ : Pred => 1)) pt.slot v
  let point := c.point.take h ++ u ++ c.point.drop (h+10)
  return ⟨products (fun _ => 1) row, c.mu, point, List.ofFn fun m => (row m).a⟩

private theorem sumSlots (f : Slot → E) : (∑ b, f (address 10 b)) = ∑ s, f s :=
  (show Bits 10 ≃ Slot from address 10).sum_comp f

private theorem start_slots (B : Predecessor (High h t) 227) (a : Output → E) (μ : Lane → E)
    (pt : SelectionHandoff.Pack E h t) :
    total normal (products (fun _ : Pred => 1)) pt.slot (slotRows a (rows B) μ pt) =
      scalar (fourth B) μ (flatPoint pt) a := by
  rw [fourth_start, selectionStart, ← sumSlots]
  simp only [total, normal, weighted, products, slotRows, Function.comp_apply,
    one_mul, SelectionHandoff.eqSlot, Equiv.symm_apply_apply, weight]

private theorem end_slots (B : Predecessor (High h t) 227) (a : Output → E) (μ : Lane → E)
    (pt : SelectionHandoff.Pack E h t) (u : Point E) :
    let row := folded bindPairs u (slotRows a (rows B) μ pt)
    (fun m => (row m).a) = SelectionHandoff.publicWeights a u ∧
    products (fun _ : Pred => 1) row =
      scalar B μ (flatPoint {pt with slot := u}) (SelectionHandoff.publicWeights a u) := by
  intro row
  have left (m : Pred) : (row m).a =
      SelectionHandoff.extend u (SelectionHandoff.slotWeights a m) := by
    rw [SelectionHandoff.extend, ← sumSlots]
    unfold row
    rw [folded_linear bindPairs (fun v => (v m).a) (fun _ _ _ => rfl)]
    simp only [slotRows, SelectionHandoff.eqSlot, Equiv.symm_apply_apply]
  refine ⟨funext fun m => (left m).trans (SelectionHandoff.public_predecessor_weights a u m).symm, ?_⟩
  rw [handoff_scalar, SelectionHandoff.handoff_evaluation, products, SelectionHandoff.terminal]
  apply sum_congr rfl
  intro m _
  rw [one_mul, left]
  apply congrArg (SelectionHandoff.extend u (SelectionHandoff.slotWeights a m) * ·)
  rw [SelectionHandoff.extend, ← sumSlots]
  unfold row
  rw [folded_linear bindPairs (fun v => (v m).b) (fun _ _ _ => rfl)]
  simp only [slotRows, SelectionHandoff.eqSlot, Equiv.symm_apply_apply]

private theorem parts (pt : SelectionHandoff.Pack E h t) :
    List.ofFn (flatPoint pt) = List.ofFn pt.sigHigh ++ List.ofFn pt.slot ++ List.ofFn pt.member := by
  simp only [flatPoint, List.ofFn_fin_append, List.append_assoc]

private theorem slot_wire (pt : SelectionHandoff.Pack E h t) (u : Point E) :
    ((List.ofFn (flatPoint pt)).drop h).take 10 = List.ofFn pt.slot ∧
    (List.ofFn (flatPoint pt)).take h ++ List.ofFn u ++ (List.ofFn (flatPoint pt)).drop (h+10) =
      List.ofFn (flatPoint {pt with slot := u}) := by
  have splice (a b c z : List E) :
      ((a++b++c).drop a.length).take b.length = b ∧
      (a++b++c).take a.length ++ z ++ (a++b++c).drop (a.length+b.length) = a++z++c := by
    rw [← List.length_append, List.drop_left, List.append_assoc a b, List.drop_left,
      List.take_left, List.take_left]
    exact ⟨rfl,rfl⟩
  rw [parts, parts]
  simpa only [List.length_ofFn] using splice (List.ofFn pt.sigHigh) (List.ofFn pt.slot)
    (List.ofFn pt.member) (List.ofFn u)

private theorem split_flat (pt : SelectionHandoff.Pack E h t) :
    segments (h := h) (t := t) (flatPoint pt) = pt := by
  simp [segments, flatPoint]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
private theorem slot_step (B : Predecessor (High h t) 227) (a : Output → E) (μ : Lane → E)
    (pt : SelectionHandoff.Pack E h t) (cs : Commits) :
    let c := wireClaim ⟨scalar (fourth B) μ (flatPoint pt) a, flatPoint pt, μ, a⟩
    Follows (fun cs' x y => cs' = cs ∧ x = y ∧ TrueClaim B y)
      (slots B c) (selectionLayer (4+h) 227 c) cs := by
  intro c
  have el := (slot_wire pt pt.slot).1
  have sub : 4+h-4 = h := by omega
  simp only [c, slots, selectionLayer, wireClaim, vector_ofFn, split_flat, slotTable_eq, sub, el]
  rw [← start_slots]
  refine Follows.bind_of (pack_complete store store_eq (fun _ : Pred => 1) pt.slot
    (slotRows a (rows B) μ pt) cs) ?_
  rintro _ ⟨us,row⟩ ⟨xs,y⟩ ⟨rfl,hu,len,hrow,hy⟩
  dsimp only at hu len hrow hy
  subst us y row
  let u : Point E := fun i => xs.getD i.val 0
  have xu : List.ofFn u = xs := ofFn_getD len
  have he := end_slots B a μ pt u
  let next : Claim E (High h t) 227 :=
    ⟨scalar B μ (flatPoint {pt with slot := u}) (SelectionHandoff.publicWeights a u),
      flatPoint {pt with slot := u}, μ, SelectionHandoff.publicWeights a u⟩
  apply Follows.ret_ret
  have hp := (slot_wire pt u).2
  rw [xu] at hp
  refine ⟨rfl, ?_, next, ?_, rfl⟩
  · dsimp only
    apply congrArg (GadgetClaim.mk _ _ _)
    change List.ofFn (fun m => (folded bindPairs u (slotRows a (rows B) μ pt) m).a) = _
    rw [he.1, ← selection_weights a u, ← xu]
    rfl
  · simp only [next, wireClaim, hp]
    change GadgetClaim.mk (products _ (folded bindPairs u (slotRows a (rows B) μ pt))) _ _ _ = _
    rw [he.2]
    apply congrArg (GadgetClaim.mk _ _ _)
    rw [← selection_weights a u, ← xu]
    rfl

theorem slots_complete (B : Predecessor (High h t) 227) (c : Claim E (High h t) 234)
    (hc : c.value = c.trueValue (fourth B)) (cs : Commits) :
    Follows (fun cs' x y => cs' = cs ∧ x = y ∧ TrueClaim B y)
      (slots B (wireClaim c)) (selectionLayer (4+h) 227 (wireClaim c)) cs := by
  rcases c with ⟨v,r,μ,a⟩
  dsimp only [Claim.trueValue] at hc
  subst v
  have step := slot_step B a μ (segments (h := h) (t := t) r) cs
  rw [constraintRows_segments] at step
  exact step

end MldsaGkr.Prover.Fixed
