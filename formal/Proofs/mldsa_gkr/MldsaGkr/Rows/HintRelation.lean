import MldsaGkr.Rows.Packets

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.Parametric MLDSA.Lemmas.Parametric.Hints

def Slot (p : Params) (raw : Bytes) (s : Fin 128) (tag : Option (Nat × Nat)) :=
  ∃ y py, (s.val < p.ω → y = raw[s.val]! ∧ py = if s.val = 0 then 0 else raw[s.val-1]!) ∧
    (∃ lo hi, packetOK (packetBits p raw s y py) lo hi) ∧
    ∃ aux, (hintRow p raw s y py).accepts aux fun ps => tag = entry ps

def HintRows (p : Params) (raw : Bytes) (h : p.Hint) : Prop :=
  raw.size = p.ω+p.k ∧ (∃ aux, (ends p raw).accepts aux (fun _ => True)) ∧
    ∃ tags : Fin 128 → Option (Nat × Nat), (∀ s, Slot p raw s (tags s)) ∧
      ∀ (i : Fin p.k) (j : Fin n), h[i][j.val] = true ↔ ∃ s, tags s = some (i.val,j.val)

def paired (p : Params) (raw : Bytes) (s : Nat) :=
  CellOK p raw s raw[s]!.toNat raw[s-1]!.toNat

theorem wired_slot (p : Params) (hp : Wide p) (raw : Bytes) (b : Bounds p raw)
    (s : Fin 128) (tag : Option (Nat × Nat)) :
    Slot p raw s tag ↔ (s.val < p.ω → paired p raw s.val) ∧
      tag = token p raw s.val raw[s.val]!.toNat := by
  have pack (y py : UInt8) : ∃ lo hi, packetOK (packetBits p raw s y py) lo hi := by
    have len := (packet_length p hp raw s y py).2
    obtain ⟨⟨lo,hi⟩,h,_⟩ := unique_limbs (packetBits p raw s y py) (by split at len <;> omega)
    exact ⟨lo,hi,h⟩
  unfold Slot
  simp only [pack, true_and, slot_iff p hp]
  by_cases live : s.val < p.ω
  · simp only [live, true_implies]
    by_cases nz : s.val = 0 <;> simp [nz, paired, CellOK, and_assoc]
  · have ge : endpoint p.ω raw p.k ≤ s.val := b.2.trans (le_of_not_gt live)
    simp [live, token, CellOK, ge, Nat.not_lt.mpr ge]
    exact fun _ => ⟨0,rfl⟩

theorem canonical_rows (p : Params) (hp : Wide p) (raw : Bytes) :
    Canonical p raw ↔ raw.size = p.ω+p.k ∧ Bounds p raw ∧ ∀ s < p.ω, paired p raw s := by
  have pk : 0 < p.k := (admissible hp).2.1
  constructor
  · rintro ⟨size, rows, pad⟩
    have h := (rows (p.k-1) (by omega)).2.1
    rw [Nat.sub_add_cancel pk] at h
    refine ⟨size, ⟨fun i hi => (rows i hi).1,h⟩, fun s hs => ⟨?_, ?_⟩⟩
    · intro nz act ne
      obtain ⟨i,hi,inside⟩ := locate (p := p) (raw := raw) act
      apply (rows i hi).2.2 s _ inside.2
      refine lt_of_le_of_ne inside.1 ?_
      cases i with
      | zero => exact Ne.symm nz
      | succ j => exact ne j (by omega)
    · intro ge
      rw [pad s ge hs]
      rfl
  · rintro ⟨size,b,ok⟩
    refine ⟨size, fun i hi => ⟨b.1 i hi, (monotone b hi le_rfl).trans b.2, ?_⟩, ?_⟩
    · intro s lo upper
      have act := upper.trans_le (monotone b hi le_rfl)
      apply (ok s (act.trans_le b.2)).1 (by omega) act
      intro j hj
      by_cases before : j < i
      · exact ((monotone b before hi.le).trans_lt lo).ne
      · exact (upper.trans_le (monotone b (Nat.succ_le_succ (le_of_not_gt before)) (by omega))).ne'
    · intro s ge hs
      exact UInt8.toNat_inj.mp ((ok s hs).2 ge)

theorem membership (p : Params) (hp : Wide p) (raw : Bytes) (b : Bounds p raw)
    (i : Fin p.k) (j : Fin n) :
    (decoded p.ω p.k raw p.k)[i][j.val] = true ↔
      ∃ s : Fin 128, token p raw s.val raw[s.val]!.toNat = some (i.val,j.val) := by
  have he := decoded_cell p.ω p.k raw p.k i.val j.val i.isLt j.isLt
  simp only [getElem!_pos, i.isLt, j.isLt, true_and, indices, segment, List.mem_map, List.mem_range'_1] at he
  refine he.trans ?_
  simp only [token_iff p hp raw b, i.isLt, true_and, Interval]
  have last : endpoint p.ω raw (i.val+1) ≤ p.ω := (monotone b i.isLt le_rfl).trans b.2
  have lim : p.ω < 128 := by rcases hp with rfl | rfl <;> decide
  constructor
  · rintro ⟨s,⟨lo,hi⟩,y⟩
    have bound : s < endpoint p.ω raw (i.val+1) := by omega
    exact ⟨⟨s, bound.trans_le (last.trans lim.le) |>.trans_le (by omega)⟩,⟨lo,bound⟩,y⟩
  · rintro ⟨s,⟨lo,hi⟩,y⟩
    exact ⟨s.val,⟨lo,by omega⟩,y⟩

theorem hint_iff (p : Params) (hp : Wide p) (raw : Bytes) (h : p.Hint) :
    HintRows p raw h ↔ p.HintBitUnpack raw = some h := by
  rw [hint_unpacked p (admissible hp), canonical_rows p hp]
  constructor
  · rintro ⟨size,ends,tags,slots,mem⟩
    have b := (end_iff p hp raw).mp ends
    have facts (s : Fin 128) := (wired_slot p hp raw b s _).mp (slots s)
    have lim : p.ω < 128 := by rcases hp with rfl | rfl <;> decide
    refine ⟨⟨size,b,fun s hs => (facts ⟨s,by omega⟩).1 hs⟩,?_⟩
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    apply Bool.eq_iff_iff.mpr
    have hm := mem ⟨i,hi⟩ ⟨j,hj⟩
    simp only [fun s => (facts s).2] at hm
    exact (membership p hp raw b ⟨i,hi⟩ ⟨j,hj⟩).trans hm.symm
  · rintro ⟨⟨size,b,ok⟩,rfl⟩
    refine ⟨size,(end_iff p hp raw).mpr b,
      fun s => token p raw s.val raw[s.val]!.toNat, ?_, membership p hp raw b⟩
    exact fun s => (wired_slot p hp raw b s _).mpr ⟨ok s.val,rfl⟩

theorem hint65 : type_of% (hint_iff p65 wide65) := hint_iff p65 wide65
theorem hint87 : type_of% (hint_iff p87 wide87) := hint_iff p87 wide87

end MldsaGkr.Rows.Parametric
