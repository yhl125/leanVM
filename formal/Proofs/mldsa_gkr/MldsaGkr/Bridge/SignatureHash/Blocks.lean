import MldsaGkr.Bridge.SignatureHash.Wiring

namespace MldsaGkr.Bridge.SignatureHash
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Rows

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

abbrev zeros := IntegerToBytes 0 1 ++ IntegerToBytes 0 1
abbrev trBytes := firstBytes (terminal stack i 16) 64
abbrev muBytes := firstBytes (terminal stack i 17) 64
def w1Bytes := bytesFromBits 768 (rawBit stack i 1318912)

private theorem low5 : ∀ z : Fin 64, bit 31 z = decide (z.val < 5) := by decide
private theorem high1 : ∀ z : Fin 64, bit top z = decide (z.val = 63) := by decide
private theorem shifted5 : ∀ z : Fin 64, bit 0x1f0000 z = decide (16 ≤ z.val ∧ z.val < 21) := by decide
@[simp] private theorem zeroBit (z : Nat) : bit 0 z = false := by simp [bit]

theorem trSize : (padded (BytesToBits (record stack i .pk))).size = 1088*10 := by
  rw [padded_size, size_bytesToBits, record_size]; decide

theorem trData (b : Nat) (hb : b < 10) (l : Fin 25) (z : Fin 64) :
    bit (trBlock stack i b l.val) z =
      if l.val < 17 then (padded (BytesToBits (record stack i .pk)))[1088*b+(64*l.val+z.val)]!
      else false := by
  by_cases hl : l.val < 17
  · let t := 1088*b+(64*l.val+z.val)
    have ht : t < 10880 := by dsimp [t]; lia
    have sz : (BytesToBits (record stack i .pk)).size = 10496 := by
      rw [size_bytesToBits, record_size]; rfl
    simp only [hl, ↓reduceIte]
    change _ = (padded _)[t]!
    rw [padded_bit _ _ (by rw [trSize]; exact ht), sz, trSize]
    by_cases hw : 17*b+l.val < 164
    · have hm : t < 10496 := by dsimp [t]; lia
      rw [ite_eq_left hm, record_bit _ _ .pk _ hm]
      simp [trBlock, Nat.not_le.mpr hl, hw, rawWord, Records.Field.base,
        show t/64 = 17*b+l.val by dsimp [t]; lia, show t%64 = z.val by dsimp [t]; lia]
    · have hm : ¬ t < 10496 := by dsimp [t]; lia
      rw [ite_eq_right hm]
      simp only [trBlock, Nat.not_le.mpr hl, hw, ↓reduceIte]
      split_ifs <;> simp only [low5, high1, zeroBit, eq_comm (a := false), decide_eq_false_iff_not, decide_eq_decide]
        <;> dsimp [t] <;> lia
  · simp [trBlock, hl, Nat.le_of_not_gt hl]

private theorem zeros_size : zeros.size = 2 := by simp [IntegerToBytes, ByteArray.size]

theorem muSize : (padded (BytesToBits (trBytes stack i ++ zeros ++ record stack i .msg))).size =
    1088 := by
  rw [padded_size, size_bytesToBits, ByteArray.size_append, ByteArray.size_append,
    record_size, firstBytes_size, zeros_size]; decide

private theorem zeroSize : (BytesToBits zeros).size = 16 := by rw [size_bytesToBits, zeros_size]
private theorem zeros_bit (t : Nat) (ht : t < 16) : (BytesToBits zeros)[t]! = false := by
  have h : IntegerToBytes 0 1 = ⟨#[0]⟩ := by
    apply ByteArray.ext
    apply Array.ext <;> simp [IntegerToBytes]
  have sz : (BytesToBits ⟨#[0]⟩).size = 8 := by rw [size_bytesToBits]; rfl
  rw [zeros, h, bits_append, read_append _ _ _ (by rw [sz]; lia), sz]
  have one (u : Nat) (hu : u < 8) : (BytesToBits ⟨#[0]⟩)[u]! = false := by
    rw [get_bytesToBits _ _ hu, show u/8 = 0 by lia]
    exact Nat.zero_testBit _
  split <;> apply one <;> lia

theorem muData (wire : MessagePrefix stack i) (b : Nat) (hb : b < 1) (l : Fin 25) (z : Fin 64) :
    bit (muBlock stack i b l.val) z =
      if l.val < 17 then (padded (BytesToBits (trBytes stack i ++ zeros ++ record stack i .msg)))[1088*b+(64*l.val+z.val)]!
      else false := by
  have hb0 : b = 0 := by lia
  subst b
  let a := BytesToBits (trBytes stack i)
  let m := BytesToBits (record stack i .msg)
  let t := 64*l.val+z.val
  have sa : a.size = 512 := by simp [a, size_bytesToBits]
  have sm : m.size = 256 := by simp [m, size_bytesToBits, record_size, Records.Field.bytes]
  have saz : (a ++ BytesToBits zeros).size = 528 := by rw [Array.size_append, sa, zeroSize]
  have sz : (BytesToBits (trBytes stack i ++ zeros ++ record stack i .msg)).size = 784 := by
    rw [bits_append, bits_append, Array.size_append]; exact (by lia : (a ++ BytesToBits zeros).size+m.size = 784)
  by_cases hl : l.val < 17
  · have ht : t < 1088 := by dsimp [t]; lia
    simp only [hl, ↓reduceIte, Nat.mul_zero, Nat.zero_add]
    change _ = (padded _)[t]!
    rw [padded_bit _ _ (by rw [muSize]; exact ht), muSize, sz]
    by_cases pre : l.val < 8
    · have h : t < 512 := by dsimp [t]; lia
      rw [ite_eq_left (show t < 784 by lia), bits_append, bits_append]
      change _ = ((a ++ BytesToBits zeros) ++ m)[t]!
      rw [read_append _ _ _ (by lia), ite_eq_left (by lia),
        read_append _ _ _ (by rw [sa, zeroSize]; lia),
        ite_eq_left (show t < a.size by lia), firstBytes_bits (terminal stack i 16) 64 t h]
      simp [muBlock, pre, show t/64 = l.val by dsimp [t]; lia, show t%64 = z.val by dsimp [t]; lia]
    · by_cases mid : l.val < 13
      · let q := 64*(l.val-8)+z.val
        have hq : q < 320 := by dsimp [q]; lia
        have eqt : t = 512+q := by dsimp [t,q]; lia
        have source := wire q hq
        unfold rawBit at source
        rw [show q/64 = l.val-8 by dsimp [q]; lia, show q%64 = z.val by dsimp [q]; lia] at source
        simp only [muBlock, pre, mid, ↓reduceIte, bit, UInt64.toNat_xor, Nat.testBit_xor]
        change (bit _ _).xor (bit _ _) = _
        rw [source]
        by_cases hm : t < 784
        · rw [ite_eq_left hm, bits_append, bits_append]
          change _ = ((a ++ BytesToBits zeros) ++ m)[t]!
          rw [read_append _ _ _ (by lia)]
          by_cases before : t < 528
          · rw [ite_eq_left (show t < (a ++ BytesToBits zeros).size by lia),
              read_append _ _ _ (by rw [sa,zeroSize]; lia), ite_eq_right (by lia),
              sa, zeros_bit _ (by lia)]
            simp [show ¬ t < 512 by lia, show l.val ≠ 12 by dsimp [t] at *; lia]
          · rw [ite_eq_right (show ¬ t < (a ++ BytesToBits zeros).size by lia), saz, record_bit stack i .msg _ (by change _ < 256; lia)]
            rw [ite_eq_left (by lia : 16 ≤ q ∧ q < 272)]
            have eqoff : t-528 = q - 16 := by lia
            simp only [eqoff, Records.Field.base, rawWord]
            by_cases pad : l.val = 12
            · simp [pad, shifted5, show ¬ 16 ≤ z.val by dsimp [t] at hm; lia]
            · simp [pad]
        · rw [ite_eq_right hm, ite_eq_right (by lia : ¬(16 ≤ q ∧ q < 272))]
          have pad : l.val = 12 := by dsimp [t] at hm; lia
          simp only [pad, ↓reduceIte, shifted5, Bool.false_xor, decide_eq_decide]
          dsimp [t] at *; lia
      · simp only [muBlock, pre, mid, ↓reduceIte, ite_eq_right (show ¬ t < 784 by dsimp [t]; lia)]
        split_ifs <;> simp only [high1, zeroBit, eq_comm (a := false), decide_eq_false_iff_not, decide_eq_decide]
          <;> dsimp [t] <;> lia
  · simp [muBlock, hl, show ¬ l.val < 8 by lia, show ¬ l.val < 13 by lia, show l.val ≠ 16 by lia]

theorem challengeSize :
    (padded (BytesToBits (muBytes stack i ++ w1Bytes stack i))).size = 1088*7 := by
  rw [padded_size, size_bytesToBits, ByteArray.size_append, firstBytes_size, w1Bytes, size_bytesFromBits]

theorem challengeData (b : Nat) (hb : b < 7) (l : Fin 25) (z : Fin 64) :
    bit (challengeBlock stack i b l.val) z =
      if l.val < 17 then (padded (BytesToBits (muBytes stack i ++ w1Bytes stack i)))[1088*b+(64*l.val+z.val)]!
      else false := by
  let t := 1088*b+(64*l.val+z.val)
  let off := 17*b+l.val
  have eqt : t = 64*off+z.val := by dsimp [t,off]; lia
  have sm : (BytesToBits (muBytes stack i)).size = 512 := by simp [size_bytesToBits]
  have sw : (BytesToBits (w1Bytes stack i)).size = 6144 := by simp [w1Bytes,size_bytesToBits]
  have sz : (BytesToBits (muBytes stack i ++ w1Bytes stack i)).size = 6656 := by
    rw [bits_append, Array.size_append, sm, sw]
  by_cases hl : l.val < 17
  · have ht : t < 7616 := by dsimp [t]; lia
    simp only [hl, ↓reduceIte]
    change _ = (padded _)[t]!
    rw [padded_bit _ _ (by rw [challengeSize]; exact ht), sz, challengeSize]
    by_cases data : off < 104
    · have hm : t < 6656 := by lia
      rw [ite_eq_left hm, bits_append, read_append _ _ _ (by lia), sm]
      by_cases pre : off < 8
      · rw [ite_eq_left (show t < 512 by lia), firstBytes_bits _ _ _ (by lia)]
        simp [challengeBlock, Nat.not_le.mpr hl, ← show off = 17*b+l.val from rfl, pre,
          show t/64 = off by lia, show t%64 = z.val by lia]
      · rw [ite_eq_right (show ¬ t < 512 by lia), w1Bytes, bytesFromBits_bits _ _ _ (by lia)]
        simp [challengeBlock, Nat.not_le.mpr hl, ← show off = 17*b+l.val from rfl, pre, data, rawBit,
          show (t-512)/64 = off-8 by lia, show (t-512)%64 = z.val by lia]
    · rw [ite_eq_right (show ¬ t < 6656 by lia)]
      simp only [challengeBlock, Nat.not_le.mpr hl, ← show off = 17*b+l.val from rfl, data,
        show ¬ off < 8 by lia, ↓reduceIte]
      split_ifs <;> simp only [low5, high1, zeroBit, eq_comm (a := false), decide_eq_false_iff_not,
        decide_eq_decide] <;> dsimp [off,t] at * <;> lia
  · simp [challengeBlock, hl, Nat.le_of_not_gt hl]

end MldsaGkr.Bridge.SignatureHash
