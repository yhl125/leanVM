import MldsaGkr.Rows.HintSlots
import MldsaGkr.Rows.HintDecoder

namespace MldsaGkr.Rows
open MLDSA.Spec
namespace Hints

/-- HintIndex binds the 80 index bytes and the preceding HintDecode.y column. The
    remaining 48 physical rows have independent input bits. HintEndpoint is in endpointRow. -/
def Source (raw : Bytes) (s : Nat) (y py : UInt8) : Prop :=
  s < 80 → y = raw[s]! ∧ py = if s = 0 then 0 else raw[s-1]!

def Slot (raw : Bytes) (s : Fin 128) (tag : Option (Nat × Nat)) : Prop :=
  ∃ (y py : UInt8), Source raw s.val y py ∧
    ∃ aux, (slotRow raw s y py).accepts aux fun ps => tag = entry ps

/-- An active HintDecode row emits (polynomial, coefficient). Its decoded vector has a
    one precisely at an emitted position. All 128 slots share HintEnds's endpoints. -/
def Relation (raw : Bytes) (h : Hint) : Prop :=
  raw.size = ω+k ∧ (∃ aux, (endpointRow raw).accepts aux (fun _ => True)) ∧
    ∃ tags : Fin 128 → Option (Nat × Nat), (∀ s, Slot raw s (tags s)) ∧
      ∀ (i : Fin k) (j : Fin n), h[i][j.val] = true ↔ ∃ s, tags s = some (i.val,j.val)

private def cell (raw : Bytes) (s : Nat) : Prop :=
  OrderedAt raw s raw[s]!.toNat raw[s-1]!.toNat ∧ (count raw 3 ≤ s → raw[s]!.toNat = 0)

private def token (raw : Bytes) (s : Nat) : Option (Nat × Nat) :=
  if s < count raw 3 then some (bucket raw s, raw[s]!.toNat) else none

private theorem wired_slot (raw : Bytes) (s : Fin 128) (tag : Option (Nat × Nat)) (bh : Bounds raw) :
    Slot raw s tag ↔ (s.val < 80 → cell raw s.val) ∧ tag = token raw s.val := by
  unfold Slot
  simp only [hd_ok _ _ _ _ _ bh]
  by_cases hs : s.val < 80
  · by_cases iz : s.val = 0
    · simp [Source, iz, cell, token, OrderedAt, and_assoc]
    · simp [Source, hs, iz, cell, token, OrderedAt, and_assoc]
  · obtain ⟨_,_,_,hd⟩ := bh
    have he : count raw 3 ≤ s.val := by lia
    simp [Source, hs, token, OrderedAt, he, Nat.not_lt.mpr he]
    exact fun _ => ⟨0,rfl⟩

private theorem row_ok (raw : Bytes) (a b : Nat) :
    HintDecoder.rowOK raw a b = true ↔
      a ≤ b ∧ b ≤ 80 ∧ ∀ s, a < s → s < b → raw[s-1]!.toNat < raw[s]!.toNat := by
  rw [HintDecoder.rowOK, Bool.and_eq_true]
  constructor
  · rintro ⟨bounds,hs⟩
    have ⟨ha,hb⟩ : a ≤ b ∧ b ≤ ω := of_decide_eq_true bounds
    refine ⟨ha,hb, fun s hlo hhi => ?_⟩
    have hc := List.all_eq_true.mp hs s (List.mem_range'_1.mpr ⟨by lia,by lia⟩)
    simpa [HintDecoder.ordered, hlo] using hc
  · rintro ⟨ha,hb,hs⟩
    refine ⟨decide_eq_true ⟨ha,hb⟩, List.all_eq_true.mpr ?_⟩
    intro s hm
    have ⟨hlo,hhi⟩ := List.mem_range'_1.mp hm
    by_cases h : a < s
    · simp [HintDecoder.ordered, h, hs s h (by lia)]
    · simp [HintDecoder.ordered, h]

private theorem padding_ok (raw : Bytes) (d : Nat) :
    HintDecoder.paddingOK raw d = true ↔ ∀ s, d ≤ s → s < 80 → raw[s]!.toNat = 0 := by
  simp only [HintDecoder.paddingOK, List.all_eq_true, List.mem_range'_1, ω, beq_iff_eq]
  constructor
  · intro h s hlo hhi
    rw [h s ⟨hlo,by lia⟩]; rfl
  · intro h s ⟨hlo,hhi⟩
    apply UInt8.toNat_inj.mp
    exact h s hlo (by lia)

private theorem valid_iff (raw : Bytes) :
    HintDecoder.valid raw ↔ raw.size = ω+k ∧ Bounds raw ∧ ∀ s < 80, cell raw s := by
  unfold HintDecoder.valid
  change raw.size = ω+k ∧ HintDecoder.rowOK raw 0 (count raw 0) = true ∧
      HintDecoder.rowOK raw (count raw 0) (count raw 1) = true ∧
      HintDecoder.rowOK raw (count raw 1) (count raw 2) = true ∧
      HintDecoder.rowOK raw (count raw 2) (count raw 3) = true ∧
      HintDecoder.paddingOK raw (count raw 3) = true ↔ _
  simp only [row_ok, padding_ok, Nat.zero_le, true_and]
  constructor
  · rintro ⟨len,⟨_,ha⟩,⟨ab,_,hb⟩,⟨bc,_,hc⟩,⟨cd,lim,hd⟩,pad⟩
    refine ⟨len, ⟨ab,bc,cd,lim⟩, fun s h80 => ⟨?_,fun hs => pad s hs h80⟩⟩
    intro nz active na nb nc
    by_cases x : s < count raw 0
    · exact ha s (by lia) x
    by_cases x' : s < count raw 1
    · exact hb s (by lia) x'
    by_cases x'' : s < count raw 2
    · exact hc s (by lia) x''
    exact hd s (by lia) active
  · rintro ⟨len,⟨ab,bc,cd,lim⟩,rows⟩
    refine ⟨len,⟨by lia,?_⟩,⟨ab,by lia,?_⟩,⟨bc,by lia,?_⟩,⟨cd,lim,?_⟩,
      fun s hs h80 => (rows s h80).2 hs⟩
    all_goals
      intro s hlo hhi
      apply (rows s (by lia)).1 <;> lia

private theorem bucket_interval (raw : Bytes) (s : Nat) (i : Fin k) (h : Bounds raw) :
    ((if i.val = 0 then 0 else count raw (i.val-1)) ≤ s ∧ s < count raw i.val) ↔
      s < count raw 3 ∧ bucket raw s = i.val := by
  obtain ⟨ab,bc,cd,_⟩ := h
  have hi := i.isLt
  change i.val < 4 at hi
  have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by lia
  rcases this with e | e | e | e <;> rw [e] <;> unfold bucket <;>
    norm_num1 <;> split_ifs <;> simp_all <;> lia

private theorem decoded_cell (raw : Bytes) (bh : Bounds raw) (i : Fin k) (j : Fin n) :
    (HintDecoder.decoded raw)[i][j.val] = true ↔ ∃ s : Fin 128, token raw s.val = some (i.val,j.val) := by
  rw [HintDecoder.decoded_row raw i]
  simp only [HintDecoder.ofPositions, Vector.getElem_ofFn]
  refine decide_eq_true_iff.trans ?_
  simp only [HintDecoder.segment, List.mem_map, List.mem_range'_1]
  change (∃ s, ((if i.val = 0 then 0 else count raw (i.val-1)) ≤ s ∧
    s < (if i.val = 0 then 0 else count raw (i.val-1)) +
      (count raw i.val - (if i.val = 0 then 0 else count raw (i.val-1)))) ∧ raw[s]!.toNat = j.val) ↔ _
  constructor
  · rintro ⟨s,⟨hlo,hhi⟩,hj⟩
    have ⟨ha,hp⟩ := (bucket_interval raw s i bh).1 ⟨hlo,by lia⟩
    have lim := bh.2.2.2
    exact ⟨⟨s,by lia⟩, by simp [token, ha, hp, hj]⟩
  · rintro ⟨s,he⟩
    unfold token at he
    split at he
    · rename_i ha
      obtain ⟨hp,hj⟩ := Prod.mk.inj (Option.some.inj he)
      have ⟨hlo,hhi⟩ := (bucket_interval raw s i bh).2 ⟨ha,hp⟩
      exact ⟨s,⟨hlo,by lia⟩,hj⟩
    · contradiction

theorem rows_iff (raw : Bytes) (h : Hint) : Relation raw h ↔ HintBitUnpack raw = some h := by
  rw [HintDecoder.unpack_iff, valid_iff]
  constructor
  · rintro ⟨len,he,tags,slots,membership⟩
    have bh := (he_ok raw).mp he
    have facts (s : Fin 128) := (wired_slot raw s (tags s) bh).mp (slots s)
    refine ⟨⟨len,bh,fun s hs => (facts ⟨s,by lia⟩).1 hs⟩, ?_⟩
    apply Vector.ext; intro i hi
    apply Vector.ext; intro j hj
    apply Bool.eq_iff_iff.mpr
    have hd := decoded_cell raw bh ⟨i,hi⟩ ⟨j,hj⟩
    have hm := membership ⟨i,hi⟩ ⟨j,hj⟩
    simp only [fun s => (facts s).2] at hm
    exact hd.trans hm.symm
  · rintro ⟨⟨len,bh,rows⟩,rfl⟩
    refine ⟨len,(he_ok raw).mpr bh,fun s => token raw s.val, ?_, decoded_cell raw bh⟩
    intro s
    exact (wired_slot raw s _ bh).mpr ⟨rows s,rfl⟩

end Hints

/-- ML-DSA specification's actual hint decoder from sigDecode, with its length and malformed-input checks. -/
theorem hint_iff (raw : Bytes) (h : Hint) : Hints.Relation raw h ↔ HintBitUnpack raw = some h :=
  Hints.rows_iff raw h

end MldsaGkr.Rows
