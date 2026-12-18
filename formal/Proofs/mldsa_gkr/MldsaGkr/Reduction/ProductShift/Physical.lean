import MldsaGkr.Bridge.PhysicalProducts

namespace MldsaGkr.Reduction.ProductShift
open MldsaGkr.Bridge PhysicalProducts Records MLDSA.Lemmas.ZEncoding

variable {p : Nat} (g : Stack (2^p))

private def kind : Table → Nat
  | .xa | .ah => 1
  | .sc | .sj => 2
  | .hd | .rd => 3

private def tag (w : BitVec 64) := w.toNat / 2^36 % 16

private theorem tag_encode {v r s k i : Nat} (hv : v < 2^23) (hr : r < 512)
    (hs : s < 16) (hk : k < 16) : tag (encode v r s k i) = k := by
  change (v + 2^23*r + 2^32*s + 2^36*k + 2^40*i) % 2^64 / 2^36 % 16 = k
  lia

private theorem word_tag (t : Table) {w : BitVec 64}
    (hw : w ∈ words g t) : tag w = kind t := by
  change w ∈ List.flatMap _ _ at hw
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hw
  obtain ⟨u, hu, he⟩ := List.mem_filterMap.mp hi
  have hu := List.mem_range.mp hu
  have byte (c : Nat → Bool) : bitValue c 8 < 2^23 := by have := bitValue_lt c 8; lia
  have rank (c : Nat → Bool) : bitValue c 8 < 512 := by have := bitValue_lt c 8; lia
  have ctr (c : Nat → Bool) : bitValue c 6 < 512 := by have := bitValue_lt c 6; lia
  have poly (c : Nat → Bool) : hdPoly c < 512 := by
    unfold hdPoly
    cases parity c 48 24 true <;> cases parity c 56 8 true <;> decide
  have mask : t.mask u := by
    by_contra off
    simp [emit, off] at he
  cases t <;> simp only [emit, mask, ite_true, Table.size, kind] at he hu ⊢
  all_goals
    repeat' split at he
    all_goals cases he
    apply tag_encode <;>
      first | exact bitValue_lt _ _ | apply byte | apply rank | apply ctr
            | apply poly | decide | lia

def leftWords := words g .xa + words g .sc + words g .hd
def rightWords := words g .ah + words g .sj + words g .rd

/-- The three equalities consumed by product descent, counting every emitted word. -/
def TaggedEqual := words g .xa = words g .ah ∧ words g .sc = words g .sj ∧
  words g .hd = words g .rd

private theorem select_kind (k : Nat) (t : Table) :
    (words g t).filter (fun w => tag w = k) = if kind t = k then words g t else 0 := by
  split
  · exact Multiset.filter_eq_self.mpr fun w hw => (word_tag g t hw).trans ‹_›
  · exact Multiset.filter_eq_nil.mpr fun w hw h => ‹kind t ≠ k› ((word_tag g t hw).symm.trans h)

theorem words_eq_iff_all : leftWords g = rightWords g ↔ TaggedEqual g := by
  constructor
  · intro h
    have sel (k : Nat) := congrArg (Multiset.filter (fun w => tag w = k)) h
    exact ⟨by simpa [leftWords, rightWords, select_kind g, kind] using sel 1,
      by simpa [leftWords, rightWords, select_kind g, kind] using sel 2,
      by simpa [leftWords, rightWords, select_kind g, kind] using sel 3⟩
  · rintro ⟨xa, sc, hd⟩
    simp [leftWords, rightWords, xa, sc, hd]

def capacity (t : Table) := ((List.range t.size).filter t.mask).length

private theorem per_position (i : Fin (2^p)) (t : Table) (rows : List Nat) :
    (rows.filterMap (emit g i t)).length ≤ (rows.filter t.mask).length := by
  induction rows with
  | nil => simp
  | cons u us ih =>
    by_cases h : t.mask u
    · cases e : emit g i t u <;> simp [h, e] <;> lia
    · simp [emit, h, ih]

theorem card_words_le (t : Table) : (words g t).card ≤ capacity t * 2^p := by
  have bound (is : List (Fin (2^p))) :
      (is.flatMap fun i => (List.range t.size).filterMap (emit g i t)).length ≤
        capacity t * is.length := by
    induction is with
    | nil => simp
    | cons i is ih =>
      have h := per_position g i t (List.range t.size)
      change _ ≤ capacity t at h
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      lia
  simpa [words] using bound (List.finRange (2^p))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
private theorem capacities :
    capacity .xa = 5376 ∧ capacity .sc = 264 ∧ capacity .hd = 80 ∧
    capacity .ah = 4096 ∧ capacity .sj = 39 ∧ capacity .rd = 1024 := by decide

theorem side_cards :
    (leftWords g).card ≤ 5720 * 2^p ∧ (rightWords g).card ≤ 5159 * 2^p := by
  obtain ⟨xa, sc, hd, ah, sj, rd⟩ := capacities
  have bound (a b c : Table) :=
    add_le_add (add_le_add (card_words_le g a) (card_words_le g b)) (card_words_le g c)
  constructor
  · simpa only [leftWords, Multiset.card_add, ← Nat.add_mul, xa, sc, hd] using bound .xa .sc .hd
  · simpa only [rightWords, Multiset.card_add, ← Nat.add_mul, ah, sj, rd] using bound .ah .sj .rd

end MldsaGkr.Reduction.ProductShift
