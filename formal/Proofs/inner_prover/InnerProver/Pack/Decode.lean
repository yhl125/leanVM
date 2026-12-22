import InnerProver.Pack.Data

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge MLDSA.Spec MLDSA.Lemmas.ZEncoding

-- Bridge.StageZero.decoded_t1, expressed on the bytes before placement.
theorem key_coeff {v : Bytes} {seed : Bytes} {t : IntPolyVec k}
    (hv : v.size = 1312) (ht : pkDecode v = some (seed,t)) (r : Fin 4) (f : Fin 256) :
    (t.get r).get f = (bitValue (fun b =>
      (BytesToBits v)[256+10*(256*r.val+f.val)+b]!) 10 : ℤ) := by
  obtain ⟨t',dec,blocks⟩ := pkDecode_shape v hv
  obtain rfl := (Prod.mk.inj (Option.some.inj (dec.symm.trans ht))).2
  let start := 32+320*r.val
  let block := v.extract start (start+320)
  have fit : start+320 ≤ v.size := by dsimp [start]; omega
  have slice : (v.extract 32 1312).extract (320*r.val) (320*(r.val+1)) = block := by
    rw [ByteArray.extract_extract,Nat.min_eq_left (show 32+320*(r.val+1) ≤ 1312 by clear * - r; omega),show 32+320*(r.val+1) = start+320 by
      dsimp [start]; omega]
  have size : block.size = 320 := by simp only [block, ByteArray.size_extract]; lia
  have h := blocks r
  rw [slice] at h
  simp only [SimpleBitUnpack, show bitlen 1023 = 10 by decide, size,
    show 32*10 = 320 by decide, bne_self_eq_false, Bool.false_eq_true, ite_false,
    Option.some.injEq] at h
  rw [← h]
  change (Vector.ofFn _)[f.val] = _
  rw [Vector.getElem_ofFn]
  change (BitsToInteger ((BytesToBits block).extract (f.val*10) ((f.val+1)*10)) : ℤ) = _
  rw [show (f.val+1)*10 = f.val*10+10 by omega,
    bitsToInteger_extract _ _ _ (by rw [size_bytesToBits,size]; omega)]
  apply congrArg Int.ofNat
  apply bitValue_congr
  intro b hb
  rw [bytesToBits_extract v start 320 _ fit (by omega)]
  rw [show 8*start+(f.val*10+b) = 256+10*(256*r.val+f.val)+b by dsimp [start]; omega]

namespace Dummy

def response := decodeZ (octets raw 2304)
def zVal (i j : Nat) : Int := 131072 - (chunk raw 18 (256*i+j) : Int)
def tVal (i j : Nat) : Int := chunk (pkNum >>> 256) 10 (256*i+j)

theorem z_eq (i : Fin 4) (j : Fin 256) : (response.get i).get j = zVal i.val j.val := by
  have e := get_decodeZ (octets raw 2304) i j i.isLt j.isLt
  rw [getElem!_pos _ i.val i.isLt,getElem!_pos _ j.val j.isLt] at e
  change (decodeZ (octets raw 2304))[i.val][j.val] = _
  refine e.trans ?_
  rw [zVal,← chunk_eq]
  apply congrArg (fun a : Nat => (131072 : ℤ) - a)
  apply bitValue_congr
  intro b hb
  rw [octets_bit _ _ _ (by omega),show 4608*i.val+18*j.val+b = 18*(256*i.val+j.val)+b by omega]

theorem t_eq {t : IntPolyVec k} (hp : pkDecode key = some (rho,t)) (i : Fin 4) (j : Fin 256) :
    (t.get i).get j = tVal i.val j.val := by
  rw [key_coeff (show key.size = 1312 from padding.pk.size_toArray) hp,key_eq,tVal,← chunk_eq]
  apply congrArg Int.ofNat
  apply bitValue_congr
  intro b hb
  rw [octets_bit _ _ _ (by omega),Nat.testBit_shiftRight,Nat.add_assoc]

theorem signature : sigDecode signed = some (challenge,response,asHint) := by
  apply (sigDecode_shape signed padding.sig.size_toArray _ _ _).mpr
  refine ⟨ch_eq.symm,?_,hint_eq.symm ▸ hint_ok⟩
  intro i
  rw [raw_eq,decodeZ_bitUnpack _ (by rw [size_octets]; rfl) i.val i.isLt,
    getElem!_pos _ i.val i.isLt]
  rfl

theorem norm : vectorInfinityNorm (response.map toRq) < γ₁-β := by
  apply (residue_norm_iff_coeff_bound _ (decodeZ_inRange _)).mpr
  have eq : ∀ i : Fin 4, ∀ j : Fin 256, |zVal i j| ≤ 130993 := by decide +kernel
  intro i hi j hj
  rw [getElem!_pos _ i hi,getElem!_pos _ j hj]
  have h := eq ⟨i,hi⟩ ⟨j,hj⟩
  rw [← z_eq] at h
  exact h

end Dummy
end MldsaGkr.Prover.Pack
