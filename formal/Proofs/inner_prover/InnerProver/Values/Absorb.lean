import InnerProver.Values.Sponge

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Inputs Bridge.SignatureHash
open Bridge.PhysicalKeccak (iw tw)
open LeanVM.Protocol.KeccakGkr (roundsFrom)

def Fits (r : Nat) (a : Array UInt8) :=
  (r = 168 ∨ r = 136) ∧ a.size+1 < (a.size/r+1)*r

theorem frame_size {r : Nat} {a : Array UInt8} (h : Fits r a) :
    (padded (BytesToBits ⟨a⟩) (8*r)).size = 8*r*(a.size/r+1) := by
  rw [padded_size, size_bytesToBits]
  simp only [ByteArray.size]
  rcases h.1 with rfl|rfl <;> omega

theorem pad_byte {r : Nat} {a : Array UInt8} (h : Fits r a)
    (j : Nat) (hj : j < (a.size/r+1)*r) :
    (frame a r)[j]! =
      if j < a.size then a[j]! else if j = a.size then 31 else
      if j+1 = (a.size/r+1)*r then 128 else 0 := by
  let m := (a.size/r+1)*r
  let v := a.push 31 ++ Array.replicate (m-a.size-1) 0
  have hi : a.size+1 < m := h.2
  have sz : v.size = m := by simp [v]; omega
  have val (i : Nat) (lt : i < m) : v[i]! =
      if i < a.size then a[i]! else if i = a.size then 31 else 0 := by
    have hl : i < v.size := sz.symm ▸ lt
    rw [getElem!_pos v i hl]
    simp only [v, Array.getElem_append, Array.size_push, Array.getElem_push, Array.getElem_replicate]
    split_ifs <;> first | rfl | omega | rw [getElem!_pos a i (by omega)]
  change (v.set! (v.size-1) (v[v.size-1]! ||| 128))[j]! = _
  rw [Array.set!_eq_setIfInBounds, set_read v _ _ j (by omega), sz, val _ (by omega),
    val j hj, ite_eq_right (by omega : ¬ m-1 < a.size), ite_eq_right (by omega : ¬ m-1 = a.size)]
  change (if m-1 = j then (0 : UInt8) ||| 128 else _) =
    if j < a.size then a[j]! else if j = a.size then 31 else if j+1 = m then 128 else 0
  change j < m at hj
  split_ifs <;> first | rfl | omega

private theorem pad_bit {r : Nat} {a : Array UInt8} (h : Fits r a)
    (t : Nat) (ht : t < 8*r*(a.size/r+1)) :
    (padded (BytesToBits ⟨a⟩) (8*r))[t]! = (frame a r)[t/8]!.toNat.testBit (t%8) := by
  have len : 8*r*(a.size/r+1) = 8*((a.size/r+1)*r) := by ring
  rw [len] at ht
  rw [padded_bit _ _ (by rw [frame_size h, len]; exact ht), frame_size h, len,
    size_bytesToBits, pad_byte h _ (by omega)]
  have five : ∀ j : Fin 8, (31 : UInt8).toNat.testBit j.val = decide (j.val < 5) := by decide
  have top : ∀ j : Fin 8, (128 : UInt8).toNat.testBit j.val = decide (j.val = 7) := by decide
  have zero : ∀ j : Fin 8, (0 : UInt8).toNat.testBit j.val = false := by decide
  let j : Fin 8 := ⟨t%8,by omega⟩
  have spare := h.2
  simp only [ByteArray.size]
  split
  · next lt => rw [get_bytesToBits _ _ lt, ite_eq_left (by omega : t/8 < a.size),
      getElem!_pos (⟨a⟩ : Bytes) _ (show t/8 < a.size by omega),getElem!_pos a _ (by omega)]; rfl
  · rw [ite_eq_right (by omega : ¬ t/8 < a.size)]
    split
    · rw [show (31 : UInt8).toNat.testBit (t%8) = decide (t%8 < 5) from five j]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
    · split
      · rw [show (128 : UInt8).toNat.testBit (t%8) = decide (t%8 = 7) from top j]
        apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
      · rw [show (0 : UInt8).toNat.testBit (t%8) = false from zero j]
        exact decide_eq_false (by omega)

private theorem byte_bit (x : UInt8) (j : Fin 8) (z : Fin 64) :
    bit (x.toUInt64 <<< (8*j.val).toUInt64) z.val =
      if j.val = z.val/8 then x.toNat.testBit (z.val%8) else false := by
  have small : 8*j.val < UInt64.size := by change 8*j.val < 2^64; omega
  change (x.toUInt64 <<< UInt64.ofNat (8*j.val)).toNat.testBit _ = _
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_ofNat_of_lt' small, Nat.mod_eq_of_lt (by omega : 8*j.val < 64),
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, UInt8.toNat_toUInt64]
  by_cases e : j.val = z.val/8
  · simp [e, show 8*(z.val/8) ≤ z.val by omega, show z.val-8*(z.val/8) = z.val%8 by omega]
  by_cases lo : z.val ≥ 8*j.val
  · have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ z.val-8*j.val by omega)
    simp [e, Nat.testBit_lt_two_pow (lt_of_lt_of_le x.toNat_lt hb)]
  · simp [e,lo]

theorem lane_bit (a : Array UInt8) (o : Nat) (u : UInt64) (z : Fin 64) :
    bit (lane a o u) z.val = (bit u z.val).xor (a[o+z.val/8]!.toNat.testBit (z.val%8)) := by
  let P (k : Nat) (v : UInt64) := bit v z.val = (bit u z.val).xor
    (if z.val/8 < k then a[o+z.val/8]!.toNat.testBit (z.val%8) else false)
  suffices P 8 (lane a o u) by simpa [P, show z.val/8 < 8 by omega] using this
  unfold lane
  apply loop (n:=8) 0 u P
  · simp [P]
  intro j v hv
  simp only [P, Nat.zero_add] at hv ⊢
  rw [show ∀ x y : UInt64, bit (x ^^^ y) z.val = (bit x z.val).xor (bit y z.val) by
    intros; simp [bit, UInt64.toNat_xor, Nat.testBit_xor], hv, byte_bit _ j z]
  by_cases eq : j.val = z.val/8
  · simp [eq]
  · simp [eq, show z.val/8 < j.val+1 ↔ z.val/8 < j.val by omega]

theorem mix_lane (a : Array UInt8) (r b : Nat) (u : KeccakState) (l : Fin 25) :
    (mix a r b u)[l.val] =
      if l.val < r/8 then lane (frame a r) (b*r+8*l.val) u[l.val] else u[l.val] := by
  let P (k : Nat) (w : KeccakState) := ∀ i : Fin 25, w[i.val] =
    if i.val < k then lane (frame a r) (b*r+8*i.val) u[i.val] else u[i.val]
  suffices P (r/8) (mix a r b u) from this l
  unfold mix
  apply loop (n:=r/8) 0 u P
  · simp [P]
  intro j w hw i
  simp only [Nat.zero_add, Vector.getElem_set! i.isLt, hw i]
  by_cases e : j.val = i.val
  · simp [e, getElem!_pos, hw i]
  · simp [e, show i.val < j.val+1 ↔ i.val < j.val by omega]

theorem mix_eq {a : Array UInt8} {r : Nat} (h : Fits r a) (b : Nat)
    (hb : b < a.size/r+1) (u : KeccakState) :
    mix a r b u = absorb u (fun j => (padded (BytesToBits ⟨a⟩) (8*r))[8*r*b+j]!) (8*r) := by
  apply state_ext
  intro l z
  rw [mix_lane, fold_bits]
  have iff : 64*l.val + z.val < 8*r ↔ l.val < r/8 := by rcases h.1 with rfl|rfl <;> omega
  by_cases hl : l.val < r/8
  · rw [ite_eq_left hl, ite_eq_left (iff.mpr hl), lane_bit]
    have ht : 8*r*b+(64*l.val+z.val) < 8*r*(a.size/r+1) := by
      rcases h.1 with rfl|rfl <;> omega
    rw [pad_bit h _ ht, show (8*r*b+(64*l.val+z.val))/8 = b*r+8*l.val+z.val/8 by
      rcases h.1 with rfl|rfl <;> omega,
      show (8*r*b+(64*l.val+z.val))%8 = z.val%8 by rcases h.1 with rfl|rfl <;> omega]
  · simp [hl,iff]

end MldsaGkr.Prover.Values
