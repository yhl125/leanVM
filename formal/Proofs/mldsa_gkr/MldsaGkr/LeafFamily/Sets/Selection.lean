import MldsaGkr.LeafFamily.Selection
import MldsaGkr.Contraction.Sets.Basis

namespace MldsaGkr.LeafFamily.Sets
open Contraction.Sets

def familyK (l : Lane) (p : Nat) (f : Fin 4) :=
  p + ((families l).getD f.val (false,0)).2

def familyStores (l : Lane) (p : Nat) (f : Fin 4) :=
  if f.val < 3 then stores p (familyK l p f) else []

theorem family_slot_value {α : Type} (u pack : Nat → α) (l : Lane) (p : Nat)
    (hp : 4 ≤ p) (f : Fin 4) (hf : f.val < 3) (j : Nat) (hj : j < familyK l p f-4) :
    ((familyStores l p f)[j]?.map (fun s => s.2.read u pack)) =
      some (if p-4 ≤ j ∧ j < p-4+10 then u (j-(p-4)) else pack j) := by
  rw [familyStores, ite_eq_left hf, selected_coordinate p _ j hp hj]
  split_ifs <;> rfl

theorem selected_once (l : Lane) (p : Nat) (f : Fin 4) (j : Nat) :
    ((familyStores l p f).map Prod.fst).count j =
      if f.val < 3 ∧ j < familyK l p f-4 then 1 else 0 := by
  unfold familyStores
  split
  · simp only [selected_write_count, ‹f.val < 3›, true_and]
  · simp [‹¬f.val < 3›]

theorem selection_window (l : Lane) (p : Nat) (hp : 4 ≤ p) (f : Fin 4) (hf : f.val < 3) :
    p-4+10 ≤ familyK l p f-4 := by
  have lo : 10 ≤ ((families l).getD f.val (false,0)).2 := by
    have : f.val = 0 ∨ f.val = 1 ∨ f.val = 2 := by omega
    rcases l with _|(_|_) <;> rcases this with a|a|a <;> rw [a] <;> decide
  unfold familyK
  omega

end MldsaGkr.LeafFamily.Sets
