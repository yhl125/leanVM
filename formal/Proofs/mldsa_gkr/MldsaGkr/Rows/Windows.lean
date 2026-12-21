import MldsaGkr.Rows.Parametric
import Gadget.Netlist.Circuit

namespace MldsaGkr.Rows.Parametric
open Gates
open Gadget.Netlist (selectedWord selectedWord_bit)
variable {B : Type} [Inhabited B] [XorOp B] [Complement B]

def pair (x y : B) : Program B (List B) := do
  let t ← andBit x y
  return [~~~x ^^^ y ^^^ t, x ^^^ t, y ^^^ t, t]

def onehot (last : Bool) (b : List B) : Program B (List B) := do
  let lo ← pair b[0]! b[1]!
  if last then
    let u ← sequence (fun i => andBit lo[i+1]! b[2]!) (List.range 3)
    let v := (b[2]! ^^^ u[0]! ^^^ u[1]! ^^^ u[2]!) :: u
    return (lo.zipWith (· ^^^ ·) v) ++ v
  else
    let hi ← pair b[2]! b[3]!
    let u ← sequence (fun i => andBit lo[i/3+1]! hi[i%3+1]!) (List.range 9)
    let h := fun a j => if a = 0 then hi[j]! ^^^ u[j-1]! ^^^ u[j+2]! ^^^ u[j+5]!
                        else u[(a-1)*3+j-1]!
    let g := fun a j => if j = 0 then lo[a]! ^^^ h a 1 ^^^ h a 2 ^^^ h a 3 else h a j
    return (List.range 16).map fun d => g (d%4) (d/4)

def width (last : Bool) : Nat := if last then 3 else 4

set_option maxHeartbeats 2000000 in
theorem onehot_eval (last : Bool) (d : Nat) (hd : d < 2^width last) :
    (onehot last (bits d (width last))).eval =
      (List.range (2^width last)).map (fun j => decide (j = d)) := by
  suffices ∀ l : Bool, ∀ i : Fin (2^width l), (onehot l (bits i.val (width l))).eval =
      (List.range (2^width l)).map (fun j => decide (j = i.val)) from this last ⟨d,hd⟩
  decide +kernel

theorem pick_table (n d : Nat) (f : Nat → Nat) (hd : d < n) :
    selectedWord ((List.range n).map f) ((List.range n).map fun j => decide (j = d)) = f d := by
  have zero (xs : List Nat) (g : Nat → Nat) :
      selectedWord (xs.map g) (xs.map fun _ => false) = 0 := by
    induction xs with
    | nil => rfl
    | cons a as ih => exact (Nat.zero_xor _).trans ih
  induction n generalizing d f with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ_eq_map]
    cases d with
    | zero =>
      simp only [List.map_cons, List.map_map, Function.comp_def, Nat.succ_ne_zero,
        decide_false, decide_true]
      change f 0 ^^^ selectedWord _ _ = f 0
      rw [zero, Nat.xor_zero]
    | succ d =>
      simp only [List.map_cons, List.map_map, Function.comp_def, Nat.succ.injEq,
        Nat.zero_ne_add_one, decide_false]
      exact (Nat.zero_xor _).trans (ih d (fun j => f (j+1)) (by omega))

def selectWindow (last : Bool) (b : List B) : Program B (Outputs B) := do
  return ([], [("oh", ← onehot last b)])

def table (z w d : Nat) := d * z * 16^w % MLDSA.Spec.q

def selection (z w : Nat) (last : Bool) (flags : List Bool) :=
  bits (selectedWord ((List.range (2^width last)).map (table z w)) flags) 23

theorem selection_bit (z w i : Nat) (last : Bool) (flags : List Bool) (hi : i < 23) :
    (selection z w last flags)[i]? =
      some ((((List.range (2^width last)).map (table z w)).zipWith
        (fun c b => c.testBit i && b) flags).foldr Bool.xor false) := by
  simp [selection, bits, selectedWord_bit, hi]

theorem window_iff (z w d : Nat) (last : Bool) (hd : d < 2^width last) (s : List Bool) :
    (∃ aux, Circuit.accepts (selectWindow last (bits d (width last))) aux
       (fun ps => s = selection z w last (port "oh" ps))) ↔ s = bits (table z w d) 23 := by
  rw [Program.exists_accepts]
  simp only [selectWindow, Program.eval_bind, Program.eval_pure, onehot_eval last d hd,
    List.not_mem_nil, false_implies, implies_true, true_and]
  change s = bits (selectedWord _ ((List.range (2^width last)).map fun j => decide (j = d))) 23 ↔ _
  rw [pick_table _ _ _ hd]

end MldsaGkr.Rows.Parametric
