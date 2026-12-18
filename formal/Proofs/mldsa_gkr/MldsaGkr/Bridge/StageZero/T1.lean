import MldsaGkr.Bridge.StageZero.Boundary
import MldsaGkr.Bridge.Frame

namespace MldsaGkr.Bridge.StageZero
open MldsaGkr.Lattice MLDSA.Spec MLDSA.Lemmas.ZEncoding Records

def pkBit {P : Nat} (g : Stack P) (i : Fin P) (r : Fin 4) (t : Fin 256) (b : Nat) : Bool :=
  if hb : b < 10 then sourceBit g i .pk
    ⟨256 + 10*(256*r.val+t.val) + b, by change _ < 8*1312; lia⟩ else false

def T1Wiring {P : Nat} {i : Fin P} (g : Stack P) (B : Boundary i) : Prop :=
  ∀ r t (b : Fin 23), bfBit B (tMember r) t b =
    if b.val < 13 then false else pkBit g i r t (b.val-13)

private theorem decoded_t1 {P : Nat} {i : Fin P} {g : Stack P} {ρ : Bytes} {t1 : IntPolyVec k}
    (hp : pkDecode (readField g i .pk) = some (ρ,t1)) (r : Fin 4) (t : Fin 256) :
    (t1.get r).get t = (bitValue (pkBit g i r t) 10 : ℤ) := by
  let pk := readField g i .pk
  have len := (raw_lengths g i).1
  obtain ⟨out, dec, blocks⟩ := pkDecode_shape pk len
  have same : out = t1 := (Prod.mk.inj (Option.some.inj (dec.symm.trans hp))).2
  subst out
  let start := 32+320*r.val
  let block := pk.extract start (start+320)
  have fit : start+320 ≤ pk.size := by dsimp [start, pk]; lia
  have slice : (pk.extract 32 1312).extract (320*r.val) (320*(r.val+1)) = block := by
    have end_le : 32+320*(r.val+1) ≤ 1312 := by clear * - r; lia
    have end_eq : 32+320*(r.val+1) = start+320 := by dsimp [start]; lia
    rw [ByteArray.extract_extract, Nat.min_eq_left end_le, end_eq]
  have size : block.size = 320 := by simp only [block, ByteArray.size_extract]; lia
  have h := blocks r
  rw [slice] at h
  simp only [SimpleBitUnpack, show bitlen 1023 = 10 by decide, size,
    show 32*10 = 320 by decide, bne_self_eq_false, Bool.false_eq_true, ite_false,
    Option.some.injEq] at h
  rw [← h]
  change (Vector.ofFn _)[t.val] = _
  rw [Vector.getElem_ofFn]
  change (BitsToInteger ((BytesToBits block).extract (t.val*10) ((t.val+1)*10)) : ℤ) = _
  rw [show (t.val+1)*10 = t.val*10+10 by lia,
    bitsToInteger_extract _ _ _ (by rw [size_bytesToBits, size]; lia)]
  apply congrArg Int.ofNat
  apply bitValue_congr
  intro b hb
  rw [bytesToBits_extract pk start 320 _ fit (by lia)]
  have addr : 8*start+(t.val*10+b) = 256+10*(256*r.val+t.val)+b := by dsimp [start]; lia
  rw [addr, pkBit, dite_eq_left hb]
  exact raw_bits g i .pk ⟨_, by change _ < 8*1312; lia⟩

/-- Integer value before the cast in scaleT1, including 1023 * 8192 = q - 1. -/
theorem t1_coefficient {P : Nat} {i : Fin P} {g : Stack P} {B : Boundary i}
    (wire : T1Wiring g B) {ρ : Bytes} {t1 : IntPolyVec k}
    (hp : pkDecode (readField g i .pk) = some (ρ,t1)) (r : Fin 4) (t : Fin 256) :
    B.W (tMember r) 0 t = (t1.get r).get t * 8192 ∧
      0 ≤ B.W (tMember r) 0 t ∧ B.W (tMember r) 0 t < q := by
  let f := bitValue (pkBit g i r t) 10
  have hf : f < 1024 := bitValue_lt _ _
  have bits : bitValue (bfBit B (tMember r) t) 23 = f * 2^13 := by
    apply Eq.trans _ (bitValue_of_testBit _ 23 (by lia : f*2^13 < 2^23))
    apply bitValue_congr
    intro b hb
    rw [wire r t ⟨b,hb⟩, Nat.testBit_mul_two_pow]
    by_cases low : b < 13
    · simp [low, Nat.not_le.mpr low]
    · simp [low, Nat.le_of_not_gt low, f, bitValue_testBit _ _ _ (by lia : b-13 < 10)]
  rw [bfWord, bits, decoded_t1 hp]
  change _ = (f : ℤ) * 8192 ∧ _ ∧ _ < (8380417 : ℤ)
  lia

theorem t1_input {P : Nat} {i : Fin P} {g : Stack P} {B : Boundary i}
    (wire : T1Wiring g B) {ρ : Bytes} {t1 : IntPolyVec k}
    (hp : pkDecode (readField g i .pk) = some (ρ,t1)) (r : Fin 4) :
    inputPoly (B.W (tMember r)) = scaleT1 (t1.get r) := by
  apply Vector.ext
  intro t ht
  simp only [inputPoly, scaleT1, Vector.getElem_ofFn, Vector.getElem_map]
  change (B.W (tMember r) 0 (⟨t,ht⟩ : Fin 256) : Zq) = _
  rw [(t1_coefficient wire hp r ⟨t,ht⟩).1, Int.cast_mul]
  rfl

end MldsaGkr.Bridge.StageZero
