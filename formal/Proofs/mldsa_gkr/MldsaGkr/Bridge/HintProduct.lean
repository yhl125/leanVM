import MldsaGkr.Rows.Hint
import MldsaGkr.Rows.HighBits

namespace MldsaGkr.Bridge.HintProduct
open MldsaGkr.Rows MLDSA.Spec

variable {P : Nat}
abbrev Cell := Fin k × Fin n
abbrev Tags := Fin 128 → Option (Nat × Nat)

/-- HintDecode.poly is two bits and HintDecode.y is one byte. -/
def hdCell (ij : Nat × Nat) : Option Cell :=
  if h : ij.1 < k ∧ ij.2 < n then some (⟨ij.1, h.1⟩, ⟨ij.2, h.2⟩) else none

/-- Binary representation of the hint lookup tuple, with stream 0 and type 3. -/
def word (p : Fin P) (c : Cell) : Nat :=
  c.2.val + 2^23 * c.1.val + 3 * 2^36 + 2^40 * p.val

private theorem word_eq {p q : Fin P} {a b : Cell} :
    word p a = word q b ↔ p = q ∧ a = b := by
  constructor
  · intro eq
    have ha : a.1.val < 4 := a.1.isLt
    have hb : b.1.val < 4 := b.1.isLt
    have hj : a.2.val < 256 := a.2.isLt
    have hl : b.2.val < 256 := b.2.isLt
    unfold word at eq
    exact ⟨Fin.ext (by lia), Prod.ext (Fin.ext (by lia)) (Fin.ext (by lia))⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def hdCells (tags : Tags) : List Cell :=
  (List.finRange 128).filterMap fun s => if s.val < 80 then (tags s).bind hdCell else none

def rdBit (rows : CommittedRounding) (i : Fin k) (j : Fin n) : Bool :=
  (rows i j).getLsbD 23

def rdCells (rows : CommittedRounding) : List Cell :=
  (List.finRange k).flatMap fun i =>
    (List.finRange n).filterMap fun j => if rdBit rows i j then some (i, j) else none

/-- Concatenate emissions, preserving multiplicity, and forget only their order. -/
def words (cells : Fin P → List Cell) : Multiset Nat :=
  ↑((List.finRange P).flatMap fun p => (cells p).map (word p))

private theorem mem_words (cells : Fin P → List Cell) (p : Fin P) (c : Cell) :
    word p c ∈ words cells ↔ c ∈ cells p := by
  change _ ∈ List.flatMap _ _ ↔ _
  simp [List.mem_flatMap, List.mem_map, word_eq, List.mem_finRange]

private theorem mem_rd (rows : CommittedRounding) (i : Fin k) (j : Fin n) :
    (i, j) ∈ rdCells rows ↔ rdBit rows i j = true := by
  simp [rdCells, List.mem_flatMap, List.mem_filterMap, List.mem_finRange]

/-- HintEnds bounds the last endpoint. An emitted pair therefore survives the public
    slot mask, and packing the two port values loses no bits. -/
private theorem emitted {raw : Bytes} {s : Fin 128} {ij : Nat × Nat}
    (he : Hints.Bounds raw) (hd : Hints.Slot raw s (some ij)) :
    s.val < 80 ∧ ij.1 < k ∧ ij.2 < n := by
  obtain ⟨y, py, _, aux⟩ := hd
  have eq := ((Hints.hd_ok raw s y py _ he).mp aux).2.2
  split at eq
  · cases Option.some.inj eq
    have := he.2.2.2
    refine ⟨by lia, ?_, y.toNat_lt⟩
    unfold Hints.bucket
    split_ifs <;> norm_num [k]
  · contradiction

private theorem mem_hd {raw : Bytes} {tags : Tags}
    (he : Hints.Bounds raw) (hd : ∀ s, Hints.Slot raw s (tags s)) (i : Fin k) (j : Fin n) :
    (i, j) ∈ hdCells tags ↔ ∃ s, tags s = some (i.val, j.val) := by
  simp [hdCells, List.mem_filterMap, List.mem_finRange, Option.bind_eq_some_iff, hdCell,
    dite_eq_iff]
  constructor
  · rintro ⟨s, _, a, b, htag, _, hi, hj⟩
    exact ⟨s, (congrArg Fin.val hi) ▸ (congrArg Fin.val hj) ▸ htag⟩
  · rintro ⟨s, htag⟩
    obtain ⟨hs, hi, hj⟩ := emitted he (htag ▸ hd s)
    exact ⟨s, hs, i.val, j.val, htag, ⟨hi, hj⟩, rfl, rfl⟩

theorem hint_product (p : Fin P)
    (raw : Bytes) (tags : Fin P → Tags) (rows : Fin P → CommittedRounding)
    (len : raw.size = ω+k)
    (he : ∃ aux, (Hints.endpointRow raw).accepts aux (fun _ => True))
    (hd : ∀ s, Hints.Slot raw s (tags p s))
    (product : words (fun q => hdCells (tags q)) =
      words (fun q => rdCells (rows q))) :
    ∃ h : Hint, HintBitUnpack raw = some h ∧
      ∀ (i : Fin k) (j : Fin n), rdBit (rows p) i j = h[i][j.val] ∧
        (h[i][j.val] = true ↔ ∃ s, tags p s = some (i.val, j.val)) := by
  have membership (i : Fin k) (j : Fin n) :
      rdBit (rows p) i j = true ↔ ∃ s, tags p s = some (i.val, j.val) := by
    rw [← mem_rd]
    have same := Iff.of_eq (congrArg (fun m : Multiset Nat => word p (i, j) ∈ m) product)
    simp only [mem_words] at same
    exact same.symm.trans (mem_hd ((Hints.he_ok raw).mp he) hd i j)
  let h : Hint := Vector.ofFn fun i => Vector.ofFn fun j => rdBit (rows p) i j
  have bit (i : Fin k) (j : Fin n) : rdBit (rows p) i j = h[i][j.val] := by simp [h]
  have ones (i : Fin k) (j : Fin n) := bit i j ▸ membership i j
  exact ⟨h, (hint_iff raw h).mp ⟨len, he, tags p, hd, ones⟩, fun i j => ⟨bit i j, ones i j⟩⟩

end MldsaGkr.Bridge.HintProduct
