import Mathlib.Data.List.Range
import LeanVM.Parameters.Generator

namespace MldsaGkr.LeafFamily

inductive Source where
  | u (index : Nat)
  | pack (index : Nat)
  deriving Repr

def source (p j : Nat) : Source :=
  if p-4 ≤ j ∧ j < p-4+10 then .u (j-(p-4)) else .pack j

/-- k is the full log_n in the schedule, including the four mu coordinates. -/
def stores (p k : Nat) := (List.range (k-4)).map fun j => (j, source p j)

def familyK (p : Nat) (f : Fin 4) : Nat :=
  p + (if f.val = 0 then 13 else if f.val = 1 then 12 else 10)

def familyStores (p : Nat) (f : Fin 4) :=
  if f.val < 3 then stores p (familyK p f) else []

theorem selected_coordinate (p k j : Nat) (_hp : 4 ≤ p) (hj : j < k-4) :
    (stores p k)[j]? = some (j, if p-4 ≤ j ∧ j < p-4+10 then
      Source.u (j-(p-4)) else Source.pack j) := by
  simp [stores, hj, source]

def Source.read {α : Type} (u pack : Nat → α) : Source → α
  | .u i => u i
  | .pack i => pack i

/-- Evaluate the ordered source assignments in a single forward routine. -/
theorem family_slot_value {α : Type} (u pack : Nat → α) (p : Nat) (hp : 4 ≤ p)
    (f : Fin 4) (hf : f.val < 3) (j : Nat) (hj : j < familyK p f-4) :
    ((familyStores p f)[j]?.map (fun s => s.2.read u pack)) =
      some (if p-4 ≤ j ∧ j < p-4+10 then u (j-(p-4)) else pack j) := by
  rw [familyStores, ite_eq_left hf, selected_coordinate p _ j hp hj]
  split_ifs <;> rfl

private theorem destinations (p k : Nat) :
    (stores p k).map Prod.fst = List.range (k-4) := by simp [stores, List.map_map, Function.comp_def]

theorem selected_write_count (p k j : Nat) :
    ((stores p k).map Prod.fst).count j = if j < k-4 then 1 else 0 := by
  rw [destinations]
  split
  · exact List.Nodup.count_of_mem List.nodup_range (List.mem_range.mpr ‹_›)
  · exact List.count_eq_zero.mpr (by simpa using ‹¬j < k-4›)

/-- Lowering relative slot numbers to field address factors uses the VM's
address window. A nonzero buffer base preserves this injectivity. -/
theorem selected_memory_distinct (base : LeanVM.Parameters.K) (hb : base ≠ 0)
    (k : Nat) (hk : k-4 ≤ 2^64-1) :
    Function.Injective (fun j : Fin (k-4) => base * LeanVM.Parameters.addressOfIndex j.val) := by
  intro i j he
  apply Fin.ext
  exact LeanVM.Parameters.gpow_injOn (i.isLt.trans_le hk) (j.isLt.trans_le hk)
    (mul_left_cancel₀ hb he)

theorem family_selection (p : Nat) (f : Fin 4) :
    familyStores p f = if f.val = 3 then [] else stores p (familyK p f) := by
  unfold familyStores
  have := f.isLt
  split_ifs <;> first | rfl | omega

end MldsaGkr.LeafFamily
