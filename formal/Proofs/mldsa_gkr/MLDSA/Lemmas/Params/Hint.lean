module

public import MLDSA.Lemmas.Params.HintDecoder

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

-- Algorithm 21.1–20.
theorem hint_canonical (p : Params) (hp : p.Admissible) (y : Bytes) :
    (∃ h, p.HintBitUnpack y = some h) ↔ Canonical p y := by
  simp [hint_unpacked p hp]

namespace Hints

-- Algorithm 20.3–10. Enumerate the set bits in increasing order.
def positions {rows : Nat} (h : Grid rows) (i : Nat) : List Nat :=
  (List.range n).filter fun j => h[i]![j]!

def active {rows : Nat} (h : Grid rows) (t : Nat) : List Nat :=
  (List.range t).flatMap (positions h)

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

-- Algorithms 20.6–10 and 21.4–15. Reconstruct every initial run of index bytes.
theorem segment_append (y : Bytes) (a b : Nat) (h : a ≤ b) :
    segment y 0 a ++ segment y a b = segment y 0 b := by
  have hr := List.range'_append_1 (s := 0) (m := a) (n := b-a)
  simp only [Nat.zero_add, Nat.add_sub_of_le h] at hr
  simp only [segment, Nat.sub_zero, ← List.map_append, hr]

theorem active_eq (limit rows : Nat) (y : Bytes) (hv : ValidRows limit y rows)
    (t : Nat) (ht : t ≤ rows) :
    active (decoded limit rows y rows) t = segment y 0 (endpoint limit y t) := by
  induction t with
  | zero => simp [active, segment, endpoint]
  | succ t ih =>
    rw [active, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      positions_eq _ _ _ hv t ht]
    exact (congrArg (· ++ indices limit y t) (ih (by omega))).trans
      (segment_append y _ _ (hv t ht).1)

theorem active_count (limit rows : Nat) (y : Bytes) (hv : ValidRows limit y rows)
    (t : Nat) (ht : t ≤ rows) :
    (active (decoded limit rows y rows) t).length = endpoint limit y t := by
  rw [active_eq _ _ _ hv _ ht]
  simp [segment]

-- Algorithm 21.16–19. Unused bytes are determined as well.
theorem segment_tail (limit : Nat) (y : Bytes) (a : Nat)
    (hz : ∀ j, a ≤ j → j < limit → y[j]! = 0) :
    segment y a limit = List.replicate (limit-a) 0 := by
  have he : segment y a limit = (List.range' a (limit-a)).map (fun _ => 0) := by
    apply List.map_congr_left
    intro j hj
    have h := List.mem_range'_1.mp hj
    rw [hz j h.1 (by omega)]
    rfl
  rw [he, List.map_const', List.length_range']

theorem whole (y : Bytes) (limit rows : Nat) (hs : y.size = limit + rows) :
    segment y 0 limit ++ (List.range rows).map (fun i => endpoint limit y (i+1)) =
      y.data.toList.map UInt8.toNat := by
  have last : (List.range rows).map (fun i => endpoint limit y (i+1)) =
      segment y limit (limit+rows) := by
    apply List.ext_getElem
    · simp [segment]
    · intro i hi hj
      simp [segment, List.getElem_range', endpoint]
  rw [last, segment_append y _ _ (by omega), ← hs]
  apply List.ext_getElem
  · simp [segment]
  · intro i hi hj
    have h : i < y.size := by simpa using hj
    simp [segment, List.getElem_range', getElem!_pos, h, ByteArray.getElem_eq_getElem_data]

end Hints

/-- Algorithm 20.1–12 on hints of weight at most ω. The endpoints count all earlier rows. -/
def HintBitPack (p : Params) (h : p.Hint) : Bytes :=
  let xs := active h p.k
  let ends := (List.range p.k).map fun i => (active h (i+1)).length
  ⟨((xs ++ List.replicate (p.ω - xs.length) 0 ++ ends).map UInt8.ofNat).toArray⟩

-- Algorithms 20.1–12 and 21.1–20. Every accepted input is in the packer's domain.
theorem hint_roundtrip (p : Params) (hp : p.Admissible) (y : Bytes) (h : p.Hint)
    (ok : p.HintBitUnpack y = some h) :
    (active h p.k).length ≤ p.ω ∧ HintBitPack p h = y := by
  obtain ⟨⟨hs,hv,hz⟩,rfl⟩ := (hint_unpacked p hp y h).mp ok
  have hd := active_count _ _ _ hv p.k le_rfl
  have hb : endpoint p.ω y p.k ≤ p.ω := by
    have hk := hp.2.1
    have he := (hv (p.k - 1) (by omega)).2.1
    rwa [Nat.sub_add_cancel hk] at he
  refine ⟨hd.trans_le hb, ?_⟩
  have he : (List.range p.k).map (fun i => (active (decoded p.ω p.k y p.k) (i+1)).length) =
      (List.range p.k).map (fun i => endpoint p.ω y (i+1)) :=
    List.map_congr_left fun i hi => active_count _ _ _ hv _ (List.mem_range.mp hi)
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [HintBitPack, List.toList_toArray]
  rw [he, hd, active_eq _ _ _ hv _ le_rfl, ← segment_tail _ _ _ hz, segment_append _ _ _ hb,
    whole y _ _ hs, List.map_map]
  simp [Function.comp_def]

-- Algorithm 21.1–20. Equality of successful decodings determines all input bytes.
theorem hint_injective (p : Params) (hp : p.Admissible) (x y : Bytes) (h : p.Hint)
    (hx : p.HintBitUnpack x = some h) (hy : p.HintBitUnpack y = some h) : x = y :=
  (hint_roundtrip p hp x h hx).2.symm.trans (hint_roundtrip p hp y h hy).2

end MLDSA.Lemmas.Parametric
