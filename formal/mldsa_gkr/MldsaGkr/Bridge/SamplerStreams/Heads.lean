import MldsaGkr.Bridge.SamplerStreams.Sponge

namespace MldsaGkr.Bridge.SamplerStreams
open MLDSA.Spec MLDSA.Lemmas.ZEncoding SignatureHash

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

def seed (f : Records.Field) := (record stack i f).extract 0 32

def headLane (f : Records.Field) (tag : UInt64) (last l : Nat) :=
  if l < 4 then rawWord stack i f.base l else if l = 4 then tag
  else if l = last then top else 0

def matrixTag (σ : Nat) := UInt64.ofNat ((σ%4) ||| ((σ/4) <<< 8) ||| (31 <<< 16))

private def coords (r j : Fin 4) := IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1

private theorem matrix_tag_bits : ∀ (r j : Fin 4) (z : Fin 64),
    bit (matrixTag (4*r.val+j.val)) z =
      (if z.val < 16 then (BytesToBits (coords r j))[z.val]! else decide (z.val < 21)) := by
  have packed : ∀ (r j : Fin 4) (z : Fin 64), bit (matrixTag (4*r.val+j.val)) z =
      (if z.val < 8 then j.val.testBit z.val else if z.val < 16 then r.val.testBit (z.val-8)
       else decide (z.val < 21)) := by decide
  intro r j z
  rw [packed]
  by_cases hz : z.val < 16
  · rw [ite_eq_left hz, coords, bits_append, read_append]
    · have size (n : Nat) : (BytesToBits (IntegerToBytes n 1)).size = 8 := by
        simp [size_bytesToBits, IntegerToBytes, ByteArray.size]
      rw [size]
      have one (n : Fin 4) (t : Nat) (ht : t < 8) :
          (BytesToBits (IntegerToBytes n.val 1))[t]! = n.val.testBit t := by
        rw [get_bytesToBits _ _ (by simpa [IntegerToBytes, ByteArray.size] using ht),
          Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
        rw [getElem!_pos (IntegerToBytes n.val 1) 0 (by simp [IntegerToBytes, ByteArray.size])]
        simp [IntegerToBytes, ByteArray.getElem_eq_getElem_data, Nat.mod_eq_of_lt (by lia : n.val < 256)]
      by_cases lo : z.val < 8
      · simp only [lo, hz, ↓reduceIte, one _ _ lo]
      · simp only [lo, hz, ↓reduceIte, one _ _ (by lia : z.val-8 < 8)]
    · simpa [size_bytesToBits, IntegerToBytes, ByteArray.size] using hz
  · simp [hz, show ¬ z.val < 8 by lia]

private theorem ball_tag_bits : ∀ z : Fin 64, bit 31 z = decide (z.val < 5) := by decide
private theorem top_bit : ∀ z : Fin 64, bit top z = decide (z.val = 63) := by decide

private theorem head_init (f : Records.Field) (extra : Bytes) (tag : UInt64) (last rate : Nat)
    (room : extra.size ≤ 2) (rates : 8*rate = 64*(last+1)) (hlast : 4 < last)
    (tagBits : ∀ z : Fin 64, bit tag z = if z.val < 8*extra.size then
      (BytesToBits extra)[z.val]! else decide (z.val < 8*extra.size+5))
    (a : KeccakState) (head : ∀ l : Fin 25, a[l.val] = headLane stack i f tag last l.val) :
    shakeInit rate (BytesToBits (seed stack i f ++ extra)) = ⟨keccakF1600 a, rate, 0⟩ := by
  have fieldLen : 32 ≤ f.bytes := by cases f <;> decide
  have recLen : 32 ≤ (record stack i f).size := by rw [record_size]; exact fieldLen
  have seedLen : (seed stack i f).size = 32 := by simp [seed, ByteArray.size_extract, recLen]
  let m := BytesToBits (seed stack i f ++ extra)
  have size : m.size = 256 + 8*extra.size := by simp [m, size_bytesToBits, seedLen, Nat.mul_add]
  apply single_init
  · change m.size+6 < 8*rate
    lia
  intro l z
  let t := 64*l.val+z.val
  change bit a[l.val] z = if t < m.size then m[t]! else decide (t < m.size+5 ∨ t+1 = 8*rate)
  rw [size, head l]
  have msg (ht : t < 256+8*extra.size) : m[t]! =
      if t < 256 then (BytesToBits (seed stack i f))[t]! else (BytesToBits extra)[t-256]! := by
    dsimp only [m]
    rw [bits_append, read_append]
    · simp only [size_bytesToBits, seedLen, Nat.reduceMul]
    · simpa only [size_bytesToBits, seedLen, Nat.reduceMul] using ht
  by_cases pre : l.val < 4
  · have ht : t < 256 := by dsimp [t]; lia
    have hm : t < 256+8*extra.size := by lia
    rw [ite_eq_left hm, msg hm, ite_eq_left ht, seed, bytesToBits_extract _ 0 32 t recLen ht]
    simp only [Nat.zero_add, Nat.mul_zero, headLane, pre, ↓reduceIte, rawWord]
    rw [record_bit stack i f _ (by lia)]
    simp [t, show (64*l.val+z.val)/64 = l.val by lia,
      show (64*l.val+z.val)%64 = z.val by lia]
  · by_cases atTag : l.val = 4
    · have offset : t = 256+z.val := by dsimp [t]; lia
      simp only [headLane, atTag, Nat.lt_irrefl, ↓reduceIte, tagBits]
      by_cases he : z.val < 8*extra.size
      · have hm : t < 256+8*extra.size := by lia
        rw [ite_eq_left he, ite_eq_left hm, msg hm, ite_eq_right (by lia),
          show t-256 = z.val by lia]
      · rw [ite_eq_right he, ite_eq_right (by lia)]
        rw [decide_eq_decide]
        lia
    · have beyond : ¬ t < 256+8*extra.size+5 := by dsimp [t]; lia
      rw [ite_eq_right (by lia)]
      simp only [headLane, pre, atTag, ↓reduceIte, beyond, false_or]
      split_ifs with endLane
      · rw [top_bit, decide_eq_decide]; dsimp [t]; lia
      · simp [bit, show t+1 ≠ 8*rate by dsimp [t]; lia]

theorem matrix_init (r j : Fin 4) (a : KeccakState)
    (head : ∀ l : Fin 25, a[l.val] = headLane stack i .pk (matrixTag (4*r.val+j.val)) 20 l.val) :
    shakeInit 168 (BytesToBits (seed stack i .pk ++ IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1)) =
      ⟨keccakF1600 a, 168, 0⟩ := by
  rw [ByteArray.append_assoc]
  have size : (coords r j).size = 2 := by simp [coords, IntegerToBytes, ByteArray.size]
  exact head_init stack i .pk (coords r j) _ 20 168 (by lia)
    rfl (by decide) (by simpa only [size, Nat.reduceMul, Nat.reduceAdd] using matrix_tag_bits r j) a head

theorem ball_init (a : KeccakState)
    (head : ∀ l : Fin 25, a[l.val] = headLane stack i .sig 31 16 l.val) :
    shakeInit 136 (BytesToBits (seed stack i .sig)) = ⟨keccakF1600 a,136,0⟩ := by
  simpa only [ByteArray.append_empty] using
    head_init stack i .sig ByteArray.empty 31 16 136 (by decide) rfl (by decide)
      (fun z => by simpa using ball_tag_bits z) a head

end MldsaGkr.Bridge.SamplerStreams
