module

public import MLDSA.Lemmas.ZEncoding.Bits

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec MLDSA.Lemmas.ZEncoding

-- Algorithms 12.1–5, 13.1–8 and 16.1–5, for byte-aligned blocks.
theorem bitsToBytes_eq (y : Message) (s : Nat) (hs : y.size = 8*s) :
    BitsToBytes y = bytesFromBits s (fun i => y[i]!) := by
  delta BitsToBytes
  apply ByteArray.ext
  apply Array.ext
  · simp [bytesFromBits, hs]
    lia
  · intro i hi hj
    simp only [bytesFromBits, Array.getElem_map, Array.getElem_range,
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

-- Algorithms 9.1–6, 16.2–4 and 28.2–4. Indexing equal-width blocks.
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

/-- Algorithms 16.1–5 and 28.1–5, including the concatenation order. -/
def pack {s : Nat} (b : Nat) (w : IntPolyVec s) : Bytes :=
  w.foldl (fun acc x => acc ++ SimpleBitPack x b) ByteArray.empty

def digits (c : Nat) (x : IntPoly) : Message :=
  x.toArray.flatMap fun a => IntegerToBits a.toNat c

theorem digits_size (c : Nat) (x : IntPoly) : (digits c x).size = n*c := by
  delta digits IntegerToBits
  simp [Array.map_const']

theorem pack_bits {s : Nat} (b : Nat) (w : IntPolyVec s) :
    BytesToBits (pack b w) = w.toArray.flatMap (digits (bitlen b)) := by
  have h := Vector.foldl_hom (xs := w) BytesToBits
    (g₁ := fun acc x => acc ++ SimpleBitPack x b)
    (g₂ := fun acc x => acc ++ digits (bitlen b) x)
    (init := ByteArray.empty) (by
      intro acc x
      rw [bytesToBits_append]
      have hs := digits_size (bitlen b) x
      exact congrArg (BytesToBits acc ++ ·) (bits_roundtrip (digits (bitlen b) x)
        (32 * bitlen b) (by rw [hs]; unfold n; omega)).symm)
  rw [show BytesToBits ByteArray.empty = #[] from by simp [BytesToBits]] at h
  exact h.symm.trans (Array.flatMap_eq_foldl ..).symm

theorem pack_size {s : Nat} (b : Nat) (w : IntPolyVec s) :
    (pack b w).size = s * (32 * bitlen b) := by
  have h := congrArg Array.size (pack_bits b w)
  rw [size_bytesToBits, size_flatMap_uniform _ _ _ (digits_size _),
    Vector.size_toArray] at h
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8)
  rw [h, Nat.mul_left_comm 8 s, ← Nat.mul_assoc 8]
  rfl

-- Algorithms 9.1–6, 16.3 and 28.3. No bound on the input is needed to read one bit.
theorem pack_bit {s : Nat} (b : Nat) (w : IntPolyVec s) (i j t : Nat)
    (hi : i < s) (hj : j < n) (ht : t < bitlen b) :
    (BytesToBits (pack b w))[n*bitlen b*i + bitlen b*j + t]! = w[i]![j]!.toNat.testBit t := by
  have he : bitlen b*j + t < n*bitlen b := by
    rw [Nat.mul_comm n]
    have := Nat.mul_le_mul_left (bitlen b) hj
    rw [Nat.mul_succ] at this
    omega
  rw [pack_bits, Nat.add_assoc, get_flatMap_uniform _ _ _ (digits_size _) i _
    (by simpa using hi) he, vector_get! _ _ hi]
  unfold digits
  rw [get_flatMap_uniform _ _ (bitlen b) (by intro x; delta IntegerToBits; simp) j t
      (by simpa using hj) ht, vector_get! _ _ hj]
  delta IntegerToBits
  simp [getElem!_pos, ht]

-- Algorithms 10.1–5, 16.3 and 18.4.
theorem pack_word {s : Nat} (b : Nat) (w : IntPolyVec s) (i j : Nat)
    (hi : i < s) (hj : j < n) (hx : w[i]![j]!.toNat < 2 ^ bitlen b) :
    bitValue (fun t => (BytesToBits (pack b w))[n*bitlen b*i + bitlen b*j + t]!)
      (bitlen b) = w[i]![j]!.toNat := by
  exact (bitValue_congr _ (fun t ht => pack_bit b w i j t hi hj ht)).trans
    (bitValue_of_testBit _ _ hx)

end MLDSA.Lemmas.Parametric
