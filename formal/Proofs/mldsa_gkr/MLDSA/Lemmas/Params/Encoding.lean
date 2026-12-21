module

public import MLDSA.Lemmas.Params.Packing
public import MLDSA.Lemmas.ZEncoding.Norm

@[expose] public section
namespace MLDSA.Lemmas.Parametric
open MLDSA.Spec
open MLDSA.Lemmas.ZEncoding (bitValue bitValue_lt bitValue_testBit bitValue_of_testBit bitValue_congr
  bytesToBits_injective size_bytesToBits bytesToBits_extract bitsToInteger_extract)

-- Tables 1–2, Algorithms 22.1–5, 23.1–5, 26.1–6 and 27.1–6.
theorem key_signature_sizes (p : Params) (hp : p.Admissible) :
    p.pkBytes = 32 + p.k * 320 ∧
    p.sigBytes = p.lambda/4 + p.l*32*(1 + bitlen (p.γ₁ - 1)) + p.ω + p.k := by
  rcases hp.1 with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

-- Table 1, Algorithms 16.3 and 28.1–5.
theorem w1_width (p : Params) (hp : p.Admissible) :
    (p.m = 44 ∧ p.wBits = 6 ∧ p.w1Bytes = 768) ∨
    (p.m = 16 ∧ p.wBits = 4 ∧
      ((p.k = 6 ∧ p.w1Bytes = 768) ∨ (p.k = 8 ∧ p.w1Bytes = 1024))) := by
  rcases hp.1 with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · exact .inr ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩

-- Algorithm 28.1–5.
theorem w1Encode_size (p : Params) (_hp : p.Admissible) (w : IntPolyVec p.k) :
    (p.w1Encode w).size = p.w1Bytes := by
  rw [show p.w1Encode w = pack p.wMax w from rfl, pack_size]
  exact (Nat.mul_assoc _ _ _).symm

def WRange (p : Params) (w : IntPolyVec p.k) : Prop :=
  ∀ i, i < p.k → ∀ j, j < n → 0 ≤ w[i]![j]! ∧ w[i]![j]! < (p.m : Int)

-- Algorithms 16.3 and 28.1–5.
theorem w1Encode_injective (p : Params) (hp : p.Admissible) (u v : IntPolyVec p.k)
    (hu : WRange p u) (hv : WRange p v) (he : p.w1Encode u = p.w1Encode v) : u = v := by
  have lim : p.m ≤ 2 ^ bitlen p.wMax := by
    change p.m ≤ 2 ^ p.wBits
    rcases w1_width p hp with ⟨hm,hb,_⟩ | ⟨hm,hb,_⟩ <;> rw [hm, hb] <;> decide
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  have read (w : IntPolyVec p.k) (hw : WRange p w) :
      (bitValue (fun t => (BytesToBits (p.w1Encode w))[n*p.wBits*i + p.wBits*j + t]!)
        p.wBits : Int) = w[i][j] := by
    have hx := hw i hi j hj
    have h := pack_word p.wMax w i j hi hj (by omega)
    rw [show p.w1Encode w = pack p.wMax w from rfl, Params.wBits, h,
      Int.toNat_of_nonneg hx.1, getElem!_pos w i hi, getElem!_pos w[i] j hj]
  exact (read u hu).symm.trans (by rw [he, read v hv])

-- Table 1, Algorithms 17.3, 19.1, 26.3 and 27.1–3.
theorem z_width (p : Params) (hp : p.Admissible) :
    (p.γ₁ = 2^17 ∧ p.zBits = 18 ∧ p.zBytes = 576) ∨
    (p.γ₁ = 2^19 ∧ p.zBits = 20 ∧ p.zBytes = 640) := by
  rcases hp.1 with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩
  · exact .inr ⟨rfl, rfl, rfl⟩

-- Algorithms 17.3, 19.1 and 27.1–3.
theorem z_layout (p : Params) (hp : p.Admissible) :
    p.γ₁ - 1 + p.γ₁ = p.zMask ∧ 2^p.zBits = 2*p.γ₁ ∧
    p.l*p.zBytes = p.l*32*(1 + bitlen (p.γ₁ - 1)) := by
  rcases hp.1 with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- Algorithm 17.1–5 via Algorithm 16 on the reflected coefficients. -/
def BitPack (w : IntPoly) (a b : Nat) : Bytes :=
  SimpleBitPack (w.map fun x => (b : Int) - x) (a + b)

-- Algorithms 17.1–5 and 19.1–6 for one polynomial.
theorem bitPack_bits (p : Params) (hp : p.Admissible) (w : IntPoly) :
    (BitPack w (p.γ₁ - 1) p.γ₁).size = p.zBytes ∧
    BytesToBits (BitPack w (p.γ₁ - 1) p.γ₁) =
      digits p.zBits (w.map fun x => (p.γ₁ : Int) - x) := by
  let x := w.map fun a => (p.γ₁ : Int) - a
  have h : (digits p.zBits x).size = 8*p.zBytes := by
    rw [digits_size]
    change 256*p.zBits = 8*(32*p.zBits)
    rw [← Nat.mul_assoc]
  have he : BytesToBits (BitPack w (p.γ₁ - 1) p.γ₁) = digits p.zBits x := by
    unfold BitPack
    rw [(z_layout p hp).1]
    exact bits_roundtrip _ p.zBytes h
  have hs := congrArg Array.size he
  rw [size_bytesToBits, h] at hs
  exact ⟨by omega, he⟩

-- Algorithms 17.1–5 and 19.1–6.
theorem bitUnpack_bitPack (p : Params) (hp : p.Admissible) (w : IntPoly)
    (hw : ∀ j, j < n → -((p.γ₁ - 1 : Nat) : Int) ≤ w[j]! ∧ w[j]! ≤ (p.γ₁ : Int)) :
    BitUnpack (BitPack w (p.γ₁ - 1) p.γ₁) (p.γ₁ - 1) p.γ₁ = some w := by
  let x := w.map fun a => (p.γ₁ : Int) - a
  have ⟨hs,he⟩ := bitPack_bits p hp w
  have hc : bitlen (p.γ₁ - 1 + p.γ₁) = p.zBits := by rw [(z_layout p hp).1]; rfl
  change _ = 32*p.zBits at hs
  simp only [BitUnpack, SimpleBitUnpack, hc, hs, he, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  change some ((Vector.ofFn fun j : Fin n => Int.ofNat (BitsToInteger
    ((digits p.zBits x).extract (j.val*p.zBits) ((j.val+1)*p.zBits)))).map
    (fun a => (p.γ₁ : Int) - a)) = some w
  congr 1
  apply Vector.ext
  intro j hj
  have hj' := Nat.mul_le_mul_right p.zBits hj
  rw [Nat.succ_mul] at hj'
  have h := hw j hj
  rw [getElem!_pos w j hj] at h
  have hx : x[j]!.toNat < 2^p.zBits := by
    rw [(z_layout p hp).2.1]
    simp only [x, getElem!_pos, hj, Vector.getElem_map]
    rcases z_width p hp with ⟨hg,_⟩ | ⟨hg,_⟩ <;> omega
  have word : bitValue (fun t => (digits p.zBits x)[j*p.zBits + t]!) p.zBits = x[j]!.toNat := by
    refine (bitValue_congr _ ?_).trans (bitValue_of_testBit _ _ hx)
    intro t ht
    unfold digits
    rw [Nat.mul_comm j, get_flatMap_uniform _ _ p.zBits (by intro a; delta IntegerToBits; simp)
      j t (by simpa using hj) ht, vector_get! _ _ hj]
    delta IntegerToBits
    simp [getElem!_pos, ht]
  simp only [Vector.getElem_map, Vector.getElem_ofFn, Nat.succ_mul]
  rw [bitsToInteger_extract _ _ _ (by rw [digits_size]; exact hj'), word, Int.ofNat_eq_natCast]
  simp only [x, getElem!_pos, hj, Vector.getElem_map]
  omega

-- Algorithm 26.2–4.
def encodeZ (p : Params) (z : IntPolyVec p.l) : Bytes :=
  z.foldl (fun acc w => acc ++ BitPack w (p.γ₁ - 1) p.γ₁) ByteArray.empty

theorem encodeZ_eq (p : Params) (hp : p.Admissible) (z : IntPolyVec p.l) :
    encodeZ p z = pack p.zMask (z.map fun w => w.map fun x => (p.γ₁ : Int) - x) := by
  unfold encodeZ BitPack pack
  rw [(z_layout p hp).1, Vector.foldl_map]

theorem encodeZ_size (p : Params) (hp : p.Admissible) (z : IntPolyVec p.l) :
    (encodeZ p z).size = p.l*p.zBytes := by
  rw [encodeZ_eq p hp, pack_size]
  rfl

-- Algorithms 19.1–6 and 27.1–4, after the challenge bytes.
def InRange (p : Params) (z : IntPolyVec p.l) : Prop :=
  ∀ i, i < p.l → ∀ j, j < n →
    -((p.γ₁ - 1 : Nat) : Int) ≤ z[i]![j]! ∧ z[i]![j]! ≤ (p.γ₁ : Int)

def decodeZ (p : Params) (v : Bytes) : IntPolyVec p.l :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (p.γ₁ : Int) - (bitValue (fun t =>
      (BytesToBits v)[n*p.zBits*i.val + p.zBits*j.val + t]!) p.zBits : Nat)

-- Algorithms 19.4 and 27.3.
theorem get_decodeZ (p : Params) (_hp : p.Admissible) (v : Bytes)
    (i j : Nat) (hi : i < p.l) (hj : j < n) :
    (decodeZ p v)[i]![j]! = (p.γ₁ : Int) - (bitValue (fun t =>
      (BytesToBits v)[n*p.zBits*i + p.zBits*j + t]!) p.zBits : Nat) := by
  simp [decodeZ, getElem!_pos, hi, hj]

-- Algorithm 19.1–6.
theorem decodeZ_inRange (p : Params) (hp : p.Admissible) (v : Bytes) :
    InRange p (decodeZ p v) := by
  intro i hi j hj
  rw [get_decodeZ p hp _ _ _ hi hj]
  have h := bitValue_lt (fun t => (BytesToBits v)[n*p.zBits*i + p.zBits*j + t]!) p.zBits
  rw [(z_layout p hp).2.1] at h
  omega

-- Algorithms 19.1–6 and 27.1–4. The slices are the signature slices without the challenge.
theorem decodeZ_bitUnpack (p : Params) (hp : p.Admissible) (v : Bytes)
    (hv : v.size = p.l*p.zBytes) (i : Nat) (hi : i < p.l) :
    BitUnpack (v.extract (p.zBytes*i) (p.zBytes*(i+1))) (p.γ₁ - 1) p.γ₁ =
      some (decodeZ p v)[i]! := by
  have hend : p.zBytes*i + p.zBytes ≤ v.size := by
    rw [hv, Nat.mul_comm p.l, ← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ]
  have hs : (v.extract (p.zBytes*i) (p.zBytes*i + p.zBytes)).size = 32 * p.zBits := by
    rw [ByteArray.size_extract, min_eq_left hend, Nat.add_sub_cancel_left]
    rfl
  have hc : bitlen (p.γ₁ - 1 + p.γ₁) = p.zBits := by rw [(z_layout p hp).1]; rfl
  simp only [BitUnpack, SimpleBitUnpack, hc, hs, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  change some ((Vector.ofFn fun j : Fin n => Int.ofNat (BitsToInteger ((BytesToBits
    (v.extract (p.zBytes*i) (p.zBytes*i + p.zBytes))).extract (j.val*p.zBits)
    ((j.val+1)*p.zBits)))).map (fun x => (p.γ₁ : Int) - x)) = _
  congr 1
  apply Vector.ext
  intro j hj
  rw [getElem!_pos (decodeZ p v) i hi]
  simp only [decodeZ, Vector.getElem_map, Vector.getElem_ofFn, Nat.succ_mul]
  congr 1
  have h8 : 8*p.zBytes = n*p.zBits := by
    change 8*(32*p.zBits) = 256*p.zBits
    rw [← Nat.mul_assoc]
  have hj' : j*p.zBits + p.zBits ≤ n*p.zBits := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hj
  rw [bitsToInteger_extract _ _ _ (by rw [size_bytesToBits, hs]; rw [← h8] at hj'; exact hj')]
  apply congrArg Int.ofNat
  apply bitValue_congr
  intro t ht
  rw [bytesToBits_extract _ _ _ _ hend (by omega), ← Nat.mul_assoc, h8, Nat.mul_comm j,
    Nat.add_assoc]

-- Algorithms 17.3, 19.4 and 26.3. Reflection followed by a full-width read.
theorem decode_encodeZ (p : Params) (hp : p.Admissible) (z : IntPolyVec p.l)
    (hz : InRange p z) : decodeZ p (encodeZ p z) = z := by
  rw [encodeZ_eq p hp]
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let w := z.map fun a => a.map fun x => (p.γ₁ : Int) - x
  have hw : w[i]![j]! = (p.γ₁ : Int) - z[i][j] := by
    simp [w, getElem!_pos, hi, hj]
  have hx := hz i hi j hj
  simp only [getElem!_pos, hi, hj] at hx
  have hb : w[i]![j]!.toNat < 2 ^ p.zBits := by
    rw [hw, (z_layout p hp).2.1]
    have hpos : 0 < p.γ₁ := by
      rcases z_width p hp with ⟨hg, _⟩ | ⟨hg, _⟩ <;> omega
    omega
  simp only [decodeZ, Vector.getElem_ofFn]
  rw [Params.zBits, pack_word p.zMask w i j hi hj hb, hw, Int.toNat_of_nonneg (by omega)]
  omega

-- Algorithms 17.3, 19.4 and 27.3. Every bit belongs to exactly one coefficient.
theorem encode_decodeZ (p : Params) (hp : p.Admissible) (v : Bytes)
    (hv : v.size = p.l*p.zBytes) : encodeZ p (decodeZ p v) = v := by
  have hs := (encodeZ_size p hp (decodeZ p v)).trans hv.symm
  apply bytesToBits_injective hs
  intro a ha
  have hpos : 0 < p.zBits := by
    rcases z_width p hp with ⟨_, hb, _⟩ | ⟨_, hb, _⟩ <;> omega
  have hn : 0 < n := by decide
  let i := a / (n*p.zBits)
  let u := a % (n*p.zBits)
  let j := u / p.zBits
  let t := u % p.zBits
  have hi : i < p.l := by
    apply (Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hpos)).mpr
    rw [hs, hv, Nat.mul_left_comm] at ha
    unfold Params.zBytes at ha
    rw [← Nat.mul_assoc 8] at ha
    exact ha
  have hj : j < n := (Nat.div_lt_iff_lt_mul hpos).mpr
    (Nat.mod_lt a (Nat.mul_pos hn hpos))
  have ht : t < p.zBits := Nat.mod_lt _ hpos
  have ha' : n*p.zBits*i + p.zBits*j + t = a := by
    rw [Nat.add_assoc, Nat.div_add_mod, Nat.div_add_mod]
  let w := (decodeZ p v).map fun x => x.map fun y => (p.γ₁ : Int) - y
  have hw : w[i]![j]! = (p.γ₁ : Int) - (decodeZ p v)[i]![j]! := by
    simp [w, getElem!_pos, hi, hj]
  rw [encodeZ_eq p hp, ← ha', Params.zBits, pack_bit p.zMask w i j t hi hj ht, hw,
    get_decodeZ p hp v i j hi hj, sub_sub_cancel, Int.toNat_natCast, bitValue_testBit _ _ _ ht]
  rfl

-- Algorithms 26.2–4 and 27.1–4, restricted to the exact domain and codomain.
def zEquiv (p : Params) (hp : p.Admissible) :
    {v : Bytes // v.size = p.l*32*(1 + bitlen (p.γ₁ - 1))} ≃
    {z : IntPolyVec p.l // InRange p z} where
  toFun v := ⟨decodeZ p v.val, decodeZ_inRange p hp _⟩
  invFun z := ⟨encodeZ p z.val, (encodeZ_size p hp _).trans (z_layout p hp).2.2⟩
  left_inv v := Subtype.ext (encode_decodeZ p hp _ (v.property.trans (z_layout p hp).2.2.symm))
  right_inv z := Subtype.ext (decode_encodeZ p hp _ z.property)

-- Algorithms 26.2–4 and 27.1–4.
theorem decodeZ_bijective (p : Params) (hp : p.Admissible) :
    Function.Bijective (fun v : {v : Bytes // v.size = p.l*32*(1 + bitlen (p.γ₁ - 1))} =>
      (⟨decodeZ p v.val, decodeZ_inRange p hp _⟩ : {z : IntPolyVec p.l // InRange p z})) :=
  (zEquiv p hp).bijective

end MLDSA.Lemmas.Parametric
