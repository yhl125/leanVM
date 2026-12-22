module

public import InnerProver.Support.HintDecoder

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec

namespace Hints

-- Algorithm 21.2–15. Endpoint after the first i polynomials.
def endpoint (limit : Nat) (y : Bytes) : Nat → Nat
  | 0 => 0
  | i+1 => y[limit+i]!.toNat

def Row (limit : Nat) (y : Bytes) (a b : Nat) : Prop :=
  a ≤ b ∧ b ≤ limit ∧ ∀ j, a < j → j < b → y[j-1]!.toNat < y[j]!.toNat

def ValidRows (limit : Nat) (y : Bytes) (t : Nat) : Prop :=
  ∀ i < t, Row limit y (endpoint limit y i) (endpoint limit y (i+1))

-- Algorithm 21.4–13.
theorem row_iff (limit : Nat) (y : Bytes) (a b : Nat) :
    rowOK limit y a b = true ↔ Row limit y a b := by
  rw [rowOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨ha,hb⟩,hs⟩
    refine ⟨ha,hb,fun j h₁ h₂ => ?_⟩
    have h := hs j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simpa [ordered, h₁] using h
  · rintro ⟨ha,hb,hs⟩
    refine ⟨⟨ha,hb⟩,fun j hj => ?_⟩
    have ⟨h₁,h₂⟩ := List.mem_range'_1.mp hj
    by_cases h : a < j
    · simp [ordered, h, hs j h (by omega)]
    · simp [ordered, h]

-- Algorithm 21.16–19.
theorem padding_iff (limit : Nat) (y : Bytes) (a : Nat) :
    paddingOK limit y a = true ↔ ∀ j, a ≤ j → j < limit → y[j]! = 0 := by
  simp only [paddingOK, List.all_eq_true, List.mem_range'_1, beq_iff_eq]
  constructor
  · exact fun h j hj hl => h j ⟨hj, by omega⟩
  · exact fun h j hj => h j hj.1 (by omega)

def indices (limit : Nat) (y : Bytes) (i : Nat) :=
  segment y (endpoint limit y i) (endpoint limit y (i+1))

def decoded (limit rows : Nat) (y : Bytes) (t : Nat) : Grid rows :=
  (List.range t).foldl (fun h i => mark h i (indices limit y i))
    (Vector.replicate rows (Vector.replicate n false))

-- Algorithm 21.1–15. The loop checks exactly the rows processed so far.
theorem loop_eq (limit rows : Nat) (y : Bytes) (t : Nat) :
    (List.range t).foldlM (rowStep limit y) (Vector.replicate rows (Vector.replicate n false), 0) =
      open Classical in
      if ValidRows limit y t then some (decoded limit rows y t, endpoint limit y t) else none := by
  classical
  induction t with
  | zero => simp [decoded, endpoint, ValidRows]
  | succ t ih =>
    have next : ValidRows limit y (t+1) ↔ ValidRows limit y t ∧
        Row limit y (endpoint limit y t) (endpoint limit y (t+1)) := Nat.forall_lt_succ_right
    rw [List.range_succ, List.foldlM_append, ih]
    by_cases h : ValidRows limit y t
    · simp [next, h, rowStep, row_iff, decoded, List.range_succ, endpoint, indices]
    · simp [next, h]

-- Algorithm 21.12. A bit records membership in exactly its own row.
theorem decoded_cell (limit rows : Nat) (y : Bytes) (t i j : Nat) (hi : i < rows) (hj : j < n) :
    (decoded limit rows y t)[i]![j]! = true ↔ i < t ∧ j ∈ indices limit y i := by
  induction t with
  | zero => simp [decoded, getElem!_pos, hi, hj]
  | succ t ih =>
    have next : decoded limit rows y (t+1) =
        mark (decoded limit rows y t) t (indices limit y t) := by
      simp [decoded, List.range_succ]
    rw [next, get_mark _ _ _ _ _ hi hj, Bool.or_eq_true, decide_eq_true_eq, ih]
    by_cases h : i = t
    · simp [h]
    · simp [h, show i < t + 1 ↔ i < t by omega]

end Hints
open Hints

/-- Algorithm 21.1–20 and Algorithm 27.1,5. Exact size, ordered rows and zero tail. -/
def Canonical (p : Params) (y : Bytes) : Prop :=
  y.size = p.ω + p.k ∧ ValidRows p.ω y p.k ∧
  ∀ j, endpoint p.ω y p.k ≤ j → j < p.ω → y[j]! = 0

theorem hint_unpacked (p : Params) (hp : p.Admissible) (y : Bytes) (h : p.Hint) :
    p.HintBitUnpack y = some h ↔ Canonical p y ∧ decoded p.ω p.k y p.k = h := by
  classical
  rw [unpack_eq p hp, unpackModel, loop_eq]
  by_cases hs : y.size = p.ω + p.k
  · by_cases hv : ValidRows p.ω y p.k
    · simp [hs, hv, Canonical, padding_iff]
    · simp [hs, hv, Canonical]
  · simp [hs, Canonical]

namespace Hints

-- Algorithm 20.3–10. Enumerate the set bits in increasing order.
def positions {rows : Nat} (h : Grid rows) (i : Nat) : List Nat :=
  (List.range n).filter fun j => h[i]![j]!

-- Algorithm 21.8–11. Adjacent strict comparisons suffice for strict order.
theorem segment_sorted (limit : Nat) (y : Bytes) (a b : Nat) (h : Row limit y a b) :
    (segment y a b).Pairwise (· < ·) := by
  apply List.IsChain.pairwise
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [segment, List.length_map, List.length_range'] at hi
  simp only [segment, List.getElem_map, List.getElem_range', Nat.one_mul]
  have hs := h.2.2 (a + (i+1)) (by omega) (by omega)
  simpa only [show a + (i+1) - 1 = a + i by omega] using hs

theorem positions_eq (limit rows : Nat) (y : Bytes) (hv : ValidRows limit y rows)
    (i : Nat) (hi : i < rows) :
    positions (decoded limit rows y rows) i = indices limit y i := by
  apply List.Pairwise.eq_of_mem_iff (List.pairwise_lt_range.filter _)
    (segment_sorted _ _ _ _ (hv i hi))
  intro j
  rw [List.mem_filter, List.mem_range]
  by_cases hj : j < n
  · have h := decoded_cell limit rows y rows i j hi hj
    exact ⟨fun a => (h.mp a.2).2, fun hmem => ⟨hj, h.mpr ⟨hi, hmem⟩⟩⟩
  · have hn : j ∉ indices limit y i := by
      intro h
      obtain ⟨a,_,ha⟩ := List.mem_map.mp h
      exact hj (ha ▸ (show y[a]!.toNat < n from UInt8.toNat_lt _))
    exact ⟨fun a => (hj a.1).elim, fun h => (hn h).elim⟩

end Hints
end MLDSA.Lemmas.Parametric
