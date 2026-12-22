import MldsaGkr.Proof.Protocol.GadgetInitial

namespace MldsaGkr.Prover.Families

open LeanVM.Parameters
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Bridge.InnerRelation (BFTables PWTable Prescribed)
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer

variable {h : Nat}

private theorem terminal_row (g : Stack (2^(4+h))) (bf : BFTables g) (pw : PWTable g)
    (f : Family) (mem : Bits (memberBits f)) (s : SelectionHandoff.Slot) (i : Fin (2^(4+h))) :
    Prescribed f.live (2^Nat.clog 2 f.live) (terminals f s (inputRow g f mem s i)) := by
  cases f with
  | eightButterflies => exact bf 0 (address 3 mem) s i
  | fourButterflies => exact bf 1 (address 2 mem) s i
  | oneButterfly => exact bf 2 (address 0 mem) s i
  | pw => exact pw s i

/-- The physical predicates give the entire joint terminal table, including padded columns. -/
theorem terminal_table (g : Stack (2^(4+h))) (bf : BFTables g) (pw : PWTable g) (f : Family) :
    ∀ b j, table (E := E) ((net f).eval (inputs g f)) b j = prescribed f.live b j := by
  intro b j
  -- Invert the two physical permutations before reading the prescribed column.
  obtain ⟨⟨v,lane⟩,rfl⟩ := (instanceIndex _).surjective b
  obtain ⟨⟨mem,s,sig⟩,rfl⟩ := (packedIndex h _).surjective v
  have ok := terminal_row g bf pw f mem s (positionIndex h (lane,sig))
  rw [terminals_eq] at ok
  specialize ok (address _ j)
  simp only [table, prescribed, Equiv.symm_apply_apply]
  by_cases lt : (address _ j).val < f.live
  · simp only [List.getElem?_map, List.getElem?_range, lt, Option.map_some,
      Option.getD_some, decide_true, Circuit.bits] at ok
    rw [ok, ite_eq_left lt, bitE_true]
  · simp only [readRow, lt, dite_false, bitE_false, ite_false]

end MldsaGkr.Prover.Families
