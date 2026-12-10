import MldsaGkr.Bridge.BallChoices.Rows
import MldsaGkr.Bridge.BallPrefix

namespace MldsaGkr.Bridge.BallChoices
open MLDSA.Spec MLDSA.Lemmas.ZEncoding SignatureHash SamplerStreams BallPrefix

private theorem prefix_add (s : ShakeStream) (a b : Nat) :
    prefixBytes s (a+b) = prefixBytes s a ++ prefixBytes (advance s a) b := by
  induction a generalizing s with
  | zero => simp [prefixBytes, advance]
  | succ a ih => simp [Nat.succ_add, prefixBytes, advance, ih]

abbrev signBits (ctilde : Bytes) := BytesToBits (signHead ctilde).1
abbrev indexBytes (ctilde : Bytes) := prefixBytes (signHead ctilde).2 264

private theorem xof_parts (ctilde : Bytes) :
    (SHAKE256 ctilde 272).data.toList = (signHead ctilde).1.data.toList ++ indexBytes ctilde ∧
      (signHead ctilde).1.size = 8 := by
  let s := shakeInit 136 (BytesToBits ctilde)
  obtain ⟨signs, rest⟩ := squeeze_parts s 8
  change (s.squeeze 272).1.data.toList = (s.squeeze 8).1.data.toList ++
    prefixBytes (s.squeeze 8).2 264 ∧ (s.squeeze 8).1.size = 8
  constructor
  · rw [(squeeze_parts s 272).1, signs, rest]
    exact prefix_add s 8 264
  · exact (congrArg List.length signs).trans (length_prefixBytes s 8)

private theorem list_byte (v : Bytes) (j : Nat) (hj : j < v.size) :
    v.data.toList[j]! = v[j]! := by
  rw [getElem!_pos v.data.toList j (show j < v.data.toList.length from hj), getElem!_pos v j hj]
  rfl

private theorem split_read (x signs : Bytes) (ys : List UInt8)
    (parts : x.data.toList = signs.data.toList ++ ys) :
    (∀ j < signs.size, x[j]! = signs[j]!) ∧
    (∀ j < ys.length, x[signs.size+j]! = ys[j]!) := by
  have len : x.size = signs.size + ys.length :=
    (congrArg List.length parts).trans List.length_append
  constructor
  · intro j hj
    rw [← list_byte x j (by lia), parts, ← list_byte signs j hj]
    have h : j < signs.data.toList.length := hj
    simp only [getElem!_pos signs.data.toList j h,
      getElem!_pos (signs.data.toList ++ ys) j (by rw [List.length_append]; lia),
      List.getElem_append_left h]
  · intro j hj
    have l : signs.data.toList.length = signs.size := rfl
    rw [← list_byte x _ (by lia), parts,
      getElem!_pos (signs.data.toList ++ ys) (signs.size+j) (by rw [List.length_append, l]; lia),
      List.getElem_append_right (by lia), getElem!_pos ys j hj]
    congr 1
    lia

private theorem lane_bit (a : KeccakState) (j b : Nat) (hb : b < 8) :
    (laneByte a j).toNat.testBit b = bit a[j/8]! (8*(j%8)+b) := by
  simp only [laneByte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  change ((_ % 2^8).testBit b) = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [bit, hb, Nat.mod_eq_of_lt (by lia : 8*(j%8) < 64)]

variable {p : Nat} (stack : Nat → UInt64) (i : Fin (2^p))

structure ByteWiring : Prop where
  challengeByte : ∀ u < 264, ∀ b < 8, scCol stack i u b = if u < 128 then
    bit (stateAt stack i 79 0)[(8+u)/8]! (8*((8+u)%8)+b)
    else bit (terminal stack i 19)[(u-128)/8]! (8*((u-128)%8)+b)
  signBit : ∀ t < 39, sjCol stack i t 8 = bit (stateAt stack i 79 0)[0]! t

abbrev ctilde := seed stack i .sig

variable {stack i}

theorem reader_bytes (wire : BallWiring stack i) (rows : ByteWiring stack i) :
    (∀ u < 264, byteAt stack i u = ((indexBytes (ctilde stack i))[u]!).toNat) ∧
    (∀ t < 39, sjCol stack i t 8 = (signBits (ctilde stack i))[t]!) := by
  let c := ctilde stack i
  let x := SHAKE256 c 272
  obtain ⟨xs, ix⟩ := ball_stream stack i wire
  obtain ⟨parts, size⟩ := xof_parts c
  obtain ⟨headByte, tailByte⟩ := split_read x _ _ parts
  rw [size] at headByte tailByte
  constructor
  · intro u hu
    let y := if u < 128 then laneByte (stateAt stack i 79 0) (8+u) else laneByte (terminal stack i 19) (u-128)
    have eq : y = x[8+u]! := ix ⟨u,hu⟩
    have ey : y = (indexBytes c)[u]! := eq.trans (tailByte u (by rwa [length_prefixBytes]))
    change bitValue (scCol stack i u) 8 = _
    rw [← ey, ← bitValue_of_testBit y.toNat 8 y.toNat_lt]
    apply bitValue_congr
    intro b hb
    rw [rows.challengeByte u hu b hb]
    by_cases lo : u < 128 <;> simp [y, lo, lane_bit _ _ _ hb]
  · intro t ht
    have eq := xs ⟨t/8, by lia⟩
    change laneByte (stateAt stack i 79 0) (t/8) = x[t/8]! at eq
    have e := eq.trans (headByte (t/8) (by lia))
    rw [rows.signBit t ht, signBits, get_bytesToBits _ _ (by change t < 8*(signHead c).1.size; lia), ← e,
      lane_bit _ _ _ (by lia), show t/8/8 = 0 by lia, show 8*(t/8%8)+t%8 = t by lia]

end MldsaGkr.Bridge.BallChoices
