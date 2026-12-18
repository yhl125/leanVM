module

public import MLDSA.Lemmas.ZEncoding.Bits

@[expose] public section
namespace MLDSA.Lemmas.ZEncoding
open MLDSA.Spec

/-- The entire z field, without challenge or hint bytes. -/
abbrev ZBytes := {v : Bytes // v.size = l*576}

/-- Exactly the integer coefficient interval of FIPS 204 Algorithm 19 for z. -/
def InRange (z : IntPolyVec l) : Prop :=
  ∀ i, i < l → ∀ j, j < n →
    -((γ₁-1 : Nat) : Int) ≤ z[i]![j]! ∧ z[i]![j]! ≤ (γ₁ : Int)

/-- Total coefficient expression; the bijection below restricts to the exact length. -/
def decodeZ (v : Bytes) : IntPolyVec l :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (γ₁ : Int) - (bitValue (fun t => (BytesToBits v)[4608*i.val+18*j.val+t]!) 18 : Nat)

@[simp] theorem get_decodeZ (v : Bytes) (i j : Nat) (hi : i < l) (hj : j < n) :
    (decodeZ v)[i]![j]! =
      (γ₁ : Int) - (bitValue (fun t => (BytesToBits v)[4608*i+18*j+t]!) 18 : Nat) := by
  simp [decodeZ, getElem!_pos, hi, hj]

theorem decodeZ_inRange (v : Bytes) : InRange (decodeZ v) := by
  intro i hi j hj
  rw [get_decodeZ _ _ _ hi hj]
  have hb := bitValue_lt (fun t => (BytesToBits v)[4608*i+18*j+t]!) 18
  norm_num [γ₁] at *
  lia

/-- The polynomial slices are the exact slices used for z in sigDecode,
    with the challenge prefix removed. -/
theorem decodeZ_bitUnpack (v : Bytes) (hv : v.size = l*576) (i : Nat) (hi : i < l) :
    BitUnpack (v.extract (576*i) (576*(i+1))) (γ₁-1) γ₁ = some (decodeZ v)[i]! := by
  have hs : (v.extract (576*i) (576*(i+1))).size = 576 := by
    simp only [ByteArray.size_extract]
    simp only [l] at hi hv
    lia
  have hc : bitlen (γ₁-1+γ₁) = 18 := by decide
  simp only [BitUnpack, SimpleBitUnpack, hc, hs]
  norm_num only [show 32*18 = 576 from rfl, bne_self_eq_false, Bool.false_eq_true,
    ite_false, Option.bind_some, Option.map_some]
  change some ((Vector.ofFn fun j : Fin n =>
    Int.ofNat (BitsToInteger ((BytesToBits (v.extract (576*i) (576*(i+1)))).extract
      (j.val*18) ((j.val+1)*18)))).map (fun x => (γ₁ : Int)-x)) = _
  congr 1
  apply Vector.ext
  intro j hj
  have hdecode := get_decodeZ v i j hi hj
  rw [getElem!_pos (decodeZ v) i hi, getElem!_pos (decodeZ v)[i] j hj] at hdecode
  rw [getElem!_pos (decodeZ v) i hi, hdecode]
  simp only [Vector.getElem_map, Vector.getElem_ofFn]
  congr 1
  have hsize : (BytesToBits (v.extract (576*i) (576*(i+1)))).size = 4608 := by
    rw [size_bytesToBits, hs]
  have hend : (j+1)*18 = j*18+18 := by lia
  rw [hend, bitsToInteger_extract _ _ _ (by simp only [n] at hj; lia)]
  apply congrArg Int.ofNat
  apply bitValue_congr
  intro t ht
  have hend' : 576*(i+1) = 576*i+576 := by lia
  rw [hend', bytesToBits_extract _ _ _ _ (by simp only [l] at hi hv; lia)
    (by simp only [n] at hj; lia)]
  congr 1
  lia

end MLDSA.Lemmas.ZEncoding
