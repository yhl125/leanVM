-- Packing lemmas adapted from ML-DSA specification RoundingGadget/Encoding and Sponge/{Layout,Encoding}
import MLDSA.Lemmas.ZEncoding.Bits

namespace MldsaGkr.Rows.Packing
open MLDSA.Spec MLDSA.Lemmas.ZEncoding

theorem bitsToBytes_eq (y : Message) (s : Nat) (hs : y.size = 8*s) :
    BitsToBytes y = bytesFromBits s (fun i => y[i]!) := by
  apply ByteArray.ext
  apply Array.ext
  · simp [BitsToBytes, bytesFromBits, hs]
    lia
  · intro i hi hj
    simp only [BitsToBytes, bytesFromBits, Array.getElem_map, Array.getElem_range,
      Array.getElem_ofFn]
    congr 1
    have hi' : i < s := by simpa [bytesFromBits] using hj
    have hm : min (8*i+8) y.size = 8*i+8 := by lia
    rw [hm, bitsToInteger_extract _ _ _ (by lia)]

theorem bits_roundtrip (y : Message) (s : Nat) (hs : y.size = 8*s) :
    BytesToBits (BitsToBytes y) = y := by
  rw [bitsToBytes_eq y s hs]
  apply Array.ext
  · simp [size_bytesToBits, hs]
  · intro i hi hj
    rw [← getElem!_pos _ i hi, ← getElem!_pos y i hj,
      bytesFromBits_bits _ _ _ (by lia)]

theorem bytesToBits_append (v w : Bytes) :
    BytesToBits (v ++ w) = BytesToBits v ++ BytesToBits w := by
  apply Array.ext
  · simp [size_bytesToBits, ByteArray.size_append, Nat.mul_add]
  · intro i hi hj
    have hi' : i < 8*(v.size+w.size) := by
      simpa [size_bytesToBits, ByteArray.size_append] using hi
    by_cases hv : i < 8*v.size
    · rw [Array.getElem_append_left (by simpa [size_bytesToBits] using hv)]
      rw [← getElem!_pos _ i hi, ← getElem!_pos (BytesToBits v) i
        (by simpa [size_bytesToBits] using hv)]
      rw [get_bytesToBits _ _ (by simpa [ByteArray.size_append] using hi'), get_bytesToBits _ _ hv,
        getElem!_pos _ _ (by simp [ByteArray.size_append]; lia),
        ByteArray.getElem_append_left (by lia), getElem!_pos _ _ (by lia)]
    · rw [Array.getElem_append_right (by simp [size_bytesToBits]; lia)]
      rw [← getElem!_pos _ i hi, ← getElem!_pos (BytesToBits w) (i-(BytesToBits v).size)
        (by simp only [size_bytesToBits]; lia)]
      simp only [size_bytesToBits]
      rw [get_bytesToBits _ _ (by simpa [ByteArray.size_append] using hi'), get_bytesToBits _ _ (by lia)]
      have hd : (i-8*v.size)/8 = i/8-v.size := by lia
      have hm : (i-8*v.size)%8 = i%8 := by lia
      rw [hd, hm, getElem!_pos _ _ (by simp [ByteArray.size_append]; lia),
        ByteArray.getElem_append_right (by lia), getElem!_pos _ _ (by lia)]

/-- Coefficients in array order, six least-significant-first bits each. -/
def coefficientBits (xs : Array Int) : Message :=
  xs.flatMap fun x => IntegerToBits x.toNat 6

theorem size_coefficientBits (xs : Array Int) :
    (coefficientBits xs).size = xs.size*6 := by
  simp [coefficientBits, IntegerToBits, Array.map_const']

theorem simpleBitPack_bits (w : IntPoly) :
    BytesToBits (SimpleBitPack w (m-1)) = coefficientBits w.toArray := by
  unfold SimpleBitPack
  rw [show bitlen (m-1) = 6 from by decide]
  apply bits_roundtrip _ 192
  change (coefficientBits w.toArray).size = _
  rw [size_coefficientBits]
  simp [n]

theorem get_append_left {α : Type} [Inhabited α] (xs ys : Array α) (i : Nat) (h : i < xs.size) :
    (xs ++ ys)[i]! = xs[i]! := by
  rw [getElem!_pos _ _ (by simp; lia), Array.getElem_append_left h,
    getElem!_pos xs i h]

theorem get_append_right {α : Type} [Inhabited α] (xs ys : Array α) (i : Nat)
    (h : xs.size ≤ i) (hi : i < xs.size + ys.size) :
    (xs ++ ys)[i]! = ys[i-xs.size]! := by
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_append_right h,
    getElem!_pos _ _ (by lia)]

theorem size_flatMap_uniform {α : Type} (xs : Array α) (f : α → Message)
    (d : Nat) (hs : ∀ x, (f x).size = d) :
    (xs.flatMap f).size = xs.size*d := by
  simp [hs, Array.map_const']

theorem get_flatMap_uniform {α : Type} [Inhabited α] (xs : Array α) (f : α → Message)
    (d : Nat) (hs : ∀ x, (f x).size = d) (c t : Nat)
    (hc : c < xs.size) (ht : t < d) :
    (xs.flatMap f)[d*c+t]! = (f xs[c]!)[t]! := by
  rcases xs with ⟨xs⟩
  induction xs generalizing c with
  | nil => simp at hc
  | cons x xs ih =>
    rw [show (⟨x :: xs⟩ : Array α) = #[x] ++ (⟨xs⟩ : Array α) from
      Array.toList_inj.mp (by simp)]
    rw [Array.flatMap_append, Array.flatMap_singleton]
    cases c with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add]
      rw [get_append_left _ _ _ (by rw [hs]; exact ht),
        get_append_left (#[x]) _ 0 (by simp)]
      rfl
    | succ c =>
      have hc' : c < xs.length := by simpa using hc
      have hprod : d*(c+1) ≤ d*xs.length := Nat.mul_le_mul_left d hc'
      simp only [Nat.mul_add, Nat.mul_one] at hprod ⊢
      rw [get_append_right _ _ _ (by rw [hs]; lia)
        (by rw [hs, size_flatMap_uniform _ _ d hs]; simp only [Array.size]; rw [Nat.mul_comm xs.length d]; lia)]
      rw [hs]
      have he : d*c+d+t-d = d*c+t := by lia
      rw [he, ih c (by simpa using hc'), get_append_right (#[x]) _ (c+1)
        (by simp) (by simp; lia)]
      simp

theorem vector_get! {α : Type} [Inhabited α] {d : Nat} (v : Vector α d)
    (i : Nat) (hi : i < d) : v.toArray[i]! = v[i]! := by
  rw [getElem!_pos _ _ (by simpa using hi), Vector.getElem_toArray,
    getElem!_pos v i hi]

def ordered (w : IntPolyVec k) := w.toArray.flatMap fun p => coefficientBits p.toArray

theorem w1_bits (w : IntPolyVec k) : BytesToBits (w1Encode w) = ordered w := by
  have hom := Vector.foldl_hom (xs := w) BytesToBits
    (g₁ := fun acc p => acc ++ SimpleBitPack p (m-1))
    (g₂ := fun acc p => acc ++ coefficientBits p.toArray)
    (init := ByteArray.empty) (by intro acc p; rw [bytesToBits_append, simpleBitPack_bits])
  have he : BytesToBits ByteArray.empty = #[] := by simp [BytesToBits]
  rw [he] at hom
  exact hom.symm.trans (Array.flatMap_eq_foldl ..).symm

theorem total_bits (w : IntPolyVec k) : (ordered w).size = 6144 := by
  unfold ordered
  rw [size_flatMap_uniform _ _ 1536 (by intro p; simp [size_coefficientBits, n])]
  simp [k]

theorem get_bit (w : IntPolyVec k) (i j b : Nat) (hi : i < k) (hj : j < n) (hb : b < 6) :
    (ordered w)[6*(256*i+j)+b]! = w[i]![j]!.toNat.testBit b := by
  unfold ordered
  rw [show 6*(256*i+j)+b = 1536*i+(6*j+b) by lia,
    get_flatMap_uniform _ _ 1536 (by intro p; simp [size_coefficientBits, n]) i _
      (by simpa using hi) (by simp only [n] at hj; lia), vector_get! _ _ hi]
  unfold coefficientBits
  rw [get_flatMap_uniform _ _ 6 (by intro x; simp [IntegerToBits]) j b
      (by simpa using hj) hb, vector_get! _ _ hj]
  simp [IntegerToBits, getElem!_pos, hb]

end MldsaGkr.Rows.Packing
