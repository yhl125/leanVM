import MldsaGkr.Bridge.BallChoices.Rows
import MldsaGkr.Bridge.HintProduct

namespace MldsaGkr.Bridge.BallChoices
open MLDSA.Lemmas.ZEncoding

def packed (pos rank y : Nat) := y + 2^23*rank + 2*2^36 + 2^40*(pos%2^24)

private theorem project {a b r s x y : Nat} (ha : a < 2^24) (hb : b < 2^24)
    (hr : r < 64) (hs : s < 64) (hx : x < 256) (hy : y < 256)
    (eq : packed a r x = packed b s y) : a = b ∧ r = s ∧ x = y := by
  simp only [packed, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at eq
  exact ⟨by lia, by lia, by lia⟩

private def batch {P : Nat} (rows : Fin P → List Nat) : Multiset Nat :=
  ↑((List.finRange P).flatMap rows)

private theorem mem_batch {P : Nat} {rows : Fin P → List Nat} {w : Nat} :
    w ∈ batch rows ↔ ∃ i, w ∈ rows i := by
  change w ∈ List.flatMap _ _ ↔ _
  simp [List.mem_flatMap, List.mem_finRange]

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

private def scLeaf (u : Nat) :=
  if u < 264 ∧ scCol stack i u 34 then some (packed i (countAt stack i u) (byteAt stack i u))
  else none

def scLeaves := (List.range 512).filterMap (scLeaf stack i)

def sjLeaves := (List.finRange 39).map fun (t : Fin 39) => packed i t.val (sjIndex stack i t)

def ExactProduct := batch (scLeaves (p := p) stack) = batch (sjLeaves (p := p) stack)

variable {stack i}

/-- Count exactly the physical emissions, including the inactive tail of the table. -/
theorem scLeaves_length (rows : RowWiring stack i) :
    (scLeaves stack i).length = countAt stack i 264 := by
  have prefixCount (v : Nat) : ((List.range v).filterMap (scLeaf stack i)).length =
      countAt stack i (min v 264) := by
    induction v with
    | zero => simpa using (count_zero rows).symm
    | succ v ih =>
      rw [List.range_succ, List.filterMap_append, List.length_append, ih]
      by_cases active : v < 264
      · have eff := (sc_ports _ (rows.accept v (by lia)) (reachable rows v (by lia))).1
        rw [Nat.min_eq_left (by lia), Nat.min_eq_left (by lia),
          show countAt stack i (v+1) = _ from count_step rows v (by lia), ← eff]
        cases gate : scCol stack i v 34 <;> simp [scLeaf, active, gate, countAt]
      · simp [scLeaf, active, Nat.min_eq_right (by lia : 264 ≤ v),
          Nat.min_eq_right (by lia : 264 ≤ v+1)]
  exact prefixCount 512

theorem source_row (cap : 2^p ≤ 2^24) (product : ExactProduct (p := p) stack) (t : Fin 39) :
    ∃ u < 264, scCol stack i u 34 = true ∧ countAt stack i u = t.val ∧
      byteAt stack i u = sjIndex stack i t := by
  have member : packed i t (sjIndex stack i t) ∈ batch (sjLeaves (p := p) stack) :=
    mem_batch.mpr ⟨i, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩⟩
  rw [← product] at member
  obtain ⟨j, h⟩ := mem_batch.mp member
  obtain ⟨u, _, emitted⟩ := List.mem_filterMap.mp h
  unfold scLeaf at emitted
  split at emitted
  next yes =>
    have ⟨pos, rank, val⟩ := project (Nat.lt_of_lt_of_le j.isLt cap) (Nat.lt_of_lt_of_le i.isLt cap)
      (bitValue_lt _ 6) (by lia) (bitValue_lt _ 8) (bitValue_lt _ 8) (Option.some.inj emitted)
    cases Fin.ext pos
    exact ⟨u, yes.1, yes.2, rank, val⟩
  next => cases emitted

end MldsaGkr.Bridge.BallChoices
