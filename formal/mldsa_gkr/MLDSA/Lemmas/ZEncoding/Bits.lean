module

public import MLDSA.Spec.Encoding
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.SplitIfs

@[expose] public section
namespace MLDSA.Lemmas.ZEncoding
open MLDSA.Spec

/-- Little-endian value of the first `c` bits. -/
def bitValue (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | c + 1 => bitValue f c + if f c then 2^c else 0

theorem bitsToInteger_eq (y : Message) :
    BitsToInteger y = bitValue (fun i => y[i]!) y.size := by
  have hfold (c : Nat) :
      (List.range c).foldl (fun x i => if y[i]! then x + 2^i else x) 0 =
        bitValue (fun i => y[i]!) c := by
    induction c with
    | zero => rfl
    | succ c ih =>
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih, bitValue]
      split <;> simp_all
  rw [← hfold]
  unfold BitsToInteger
  simp_rw [← apply_ite]
  simp [List.forIn_pure_yield_eq_foldl, List.range_eq_range']

theorem bitValue_lt (f : Nat → Bool) (c : Nat) : bitValue f c < 2^c := by
  induction c with
  | zero => simp [bitValue]
  | succ c ih =>
    simp only [bitValue, Nat.pow_succ]
    split <;> lia

theorem bitValue_testBit (f : Nat → Bool) (c i : Nat) (hi : i < c) :
    (bitValue f c).testBit i = f i := by
  induction c with
  | zero => lia
  | succ c ih =>
    have hb := bitValue_lt f c
    simp only [bitValue]
    by_cases h : i < c
    · split
      · rw [Nat.add_comm, Nat.testBit_two_pow_add_gt h, ih h]
      · simpa using ih h
    · have he : i = c := by lia
      subst i
      have hz := Nat.testBit_lt_two_pow hb
      split <;> simp_all [Nat.add_comm, Nat.testBit_two_pow_add_eq]

theorem bitValue_of_testBit (x c : Nat) (hx : x < 2^c) :
    bitValue (x.testBit) c = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < c
  · exact bitValue_testBit _ _ _ hi
  · have hp : 2^c ≤ 2^i := Nat.pow_le_pow_right (by decide) (by lia)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bitValue_lt _ _) hp),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx hp)]

theorem bitValue_congr {f g : Nat → Bool} (c : Nat)
    (h : ∀ i, i < c → f i = g i) : bitValue f c = bitValue g c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [bitValue, ih (fun i hi => h i (by lia)), h c (by lia)]

/-- Assemble bytes from consecutive groups of eight bits. -/
def bytesFromBits (s : Nat) (f : Nat → Bool) : Bytes :=
  ⟨Array.ofFn fun i : Fin s =>
    UInt8.ofNat (bitValue (fun j => f (8*i.val+j)) 8)⟩

@[simp] theorem size_bytesFromBits (s : Nat) (f : Nat → Bool) :
    (bytesFromBits s f).size = s := by simp [bytesFromBits, ByteArray.size]

theorem size_bytesToBits (v : Bytes) : (BytesToBits v).size = 8*v.size := by
  simp [BytesToBits]

theorem get_bytesToBits (v : Bytes) (i : Nat) (hi : i < 8*v.size) :
    (BytesToBits v)[i]! = v[i/8]!.toNat.testBit (i%8) := by
  simp [BytesToBits, getElem!_pos, hi]

theorem get_bytesFromBits (s : Nat) (f : Nat → Bool) (i : Nat) (hi : i < s) :
    (bytesFromBits s f)[i]!.toNat = bitValue (fun j => f (8*i+j)) 8 := by
  rw [getElem!_pos _ _ (by simpa using hi)]
  change ((Array.ofFn fun k : Fin s =>
    UInt8.ofNat (bitValue (fun j => f (8*k.val+j)) 8))[i]'(by simpa using hi)).toNat = _
  simp only [Array.getElem_ofFn]
  exact UInt8.toNat_ofNat_of_lt' (by simpa [UInt8.size] using bitValue_lt (fun j => f (8*i+j)) 8)

theorem bytesFromBits_bits (s : Nat) (f : Nat → Bool) (i : Nat) (hi : i < 8*s) :
    (BytesToBits (bytesFromBits s f))[i]! = f i := by
  rw [get_bytesToBits _ _ (by simpa using hi), get_bytesFromBits _ _ _ (by lia),
    bitValue_testBit _ _ _ (by lia)]
  congr 1
  lia

theorem bytesToBits_injective {v w : Bytes} (hs : v.size = w.size)
    (h : ∀ i, i < 8*v.size → (BytesToBits v)[i]! = (BytesToBits w)[i]!) : v = w := by
  apply ByteArray.ext
  apply Array.ext
  · exact hs
  · intro i hi hj
    have hiv : i < v.size := hi
    have hiw : i < w.size := hj
    apply UInt8.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases h8 : j < 8
    · have hi8 : 8*i+j < 8*v.size := by lia
      have he := h (8*i+j) hi8
      rw [get_bytesToBits _ _ hi8, get_bytesToBits _ _ (by lia)] at he
      have hd : (8*i+j)/8 = i := by lia
      have hm : (8*i+j)%8 = j := by lia
      rw [hd, hm, getElem!_pos v i hiv, getElem!_pos w i hiw] at he
      exact he
    · have hp : 2^8 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by lia)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) hp),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt8.toNat_lt _) hp)]

theorem bitsToInteger_extract (y : Message) (start count : Nat)
    (h : start+count ≤ y.size) :
    BitsToInteger (y.extract start (start+count)) =
      bitValue (fun t => y[start+t]!) count := by
  rw [bitsToInteger_eq]
  have hs : (y.extract start (start+count)).size = count := by
    simp only [Array.size_extract]
    lia
  rw [hs]
  apply bitValue_congr
  intro t ht
  rw [getElem!_pos _ _ (by lia), Array.getElem_extract,
    getElem!_pos y (start+t) (by lia)]

theorem bytesToBits_extract (v : Bytes) (start count t : Nat)
    (h : start+count ≤ v.size) (ht : t < 8*count) :
    (BytesToBits (v.extract start (start+count)))[t]! =
      (BytesToBits v)[8*start+t]! := by
  have hs : (v.extract start (start+count)).size = count := by
    simp only [ByteArray.size_extract]
    lia
  rw [get_bytesToBits _ _ (by lia), get_bytesToBits _ _ (by lia),
    getElem!_pos (v.extract start (start+count)) (t/8) (by lia),
    ByteArray.getElem_extract]
  have hd : (8*start+t)/8 = start+t/8 := by lia
  have hm : (8*start+t)%8 = t%8 := by lia
  rw [hd, hm, getElem!_pos v (start+t/8) (by lia)]

end MLDSA.Lemmas.ZEncoding
