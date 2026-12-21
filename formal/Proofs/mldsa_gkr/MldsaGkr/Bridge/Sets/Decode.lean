import MldsaGkr.Bridge.Sets.Hints

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.Parametric Rows Rows.Parametric
open MLDSA.Lemmas.ZEncoding (bitValue bitValue_congr bytesToBits_extract bitsToInteger_extract
  size_bytesToBits bytesToBits_injective)

variable {p : Params} {v : View}

private theorem unpack_all {m : Nat} {α β : Type} {fields : Fin m → α} {unpack : α → Option β}
    {out : Fin m → β} (h : ∀ i, unpack (fields i) = some (out i)) :
    (Vector.ofFn fields).mapM unpack = some (Vector.ofFn out) := by
  have mapped {γ : Type} (f : Fin m → γ) : (Vector.ofFn id).map f = Vector.ofFn f := by
    rw [Vector.map_ofFn]; rfl
  rw [← mapped fields, Vector.mapM_map, show unpack ∘ fields = fun i => some (out i) from funext h]
  exact (Vector.mapM_pure (m := Option) out).trans (congrArg some (mapped out))

def keyBit (p : Params) (v : View) (r j b : Nat) :=
  (BytesToBits (pk p v))[256+10*(256*r+j)+b]!

def keyPolys (p : Params) (v : View) : IntPolyVec p.k :=
  Vector.ofFn fun r => Vector.ofFn fun j => (bitValue (keyBit p v r.val j.val) 10 : Int)

theorem key_decode (p : Params) (v : View) : p.pkDecode (pk p v) = some (rho p v,keyPolys p v) := by
  let field (r : Fin p.k) := (pk p v).extract (32+t1Bytes*r.val) (32+t1Bytes*(r.val+1))
  let poly (r : Fin p.k) : IntPoly :=
    Vector.ofFn fun j => (bitValue (keyBit p v r.val j.val) 10 : Int)
  have len : (pk p v).size = 32+p.k*320 := (lengths p v).1
  have unpack (r : Fin p.k) : SimpleBitUnpack (field r) t1Mask = some (poly r) := by
    let off := 32+320*r.val
    have endEq : field r = (pk p v).extract off (off+320) := by
      unfold field off
      rw [show t1Bytes = 320 by rfl, Nat.mul_succ,Nat.add_assoc]
    have fit : off+320 ≤ (pk p v).size := by unfold off; omega
    have size : (field r).size = 320 := by rw [endEq,ByteArray.size_extract]; omega
    simp only [SimpleBitUnpack,show bitlen t1Mask = 10 by rfl,size,Nat.reduceMul,
      bne_self_eq_false,Bool.false_eq_true,ite_false,Option.some.injEq]
    apply Vector.ext
    intro j hj
    have lt : j < 256 := hj
    simp only [poly,Vector.getElem_ofFn]
    rw [show (j+1)*10 = j*10+10 by omega, bitsToInteger_extract _ _ _
      (by rw [size_bytesToBits,size]; omega)]
    apply congrArg Int.ofNat
    apply bitValue_congr
    intro b hb
    rw [endEq,bytesToBits_extract _ _ _ _ fit (by omega), keyBit,
      show 8*off+(j*10+b) = 256+10*(256*r.val+j)+b by unfold off; omega]
  have all := unpack_all (unpack := (SimpleBitUnpack · t1Mask)) unpack
  dsimp only [field] at all
  simp only [Params.pkDecode, (lengths p v).1,bne_self_eq_false,Bool.false_eq_true,ite_false,all]
  unfold rho
  rfl

theorem signature_decode (hp : Wide p) (decoded : p.HintBitUnpack (hints p v) = some (flags p v)) :
    p.sigDecode (sig p v) = some (ct p v,decodeZ p (body p v),flags p v) := by
  let field (i : Fin p.l) := (sig p v).extract (p.challengeBytes+p.zBytes*i.val)
    (p.challengeBytes+p.zBytes*(i.val+1))
  have unpack (i : Fin p.l) : BitUnpack (field i) (p.γ₁-1) p.γ₁ = some (decodeZ p (body p v))[i.val] := by
    have le : p.challengeBytes+p.zBytes*(i.val+1) ≤ p.hintOffset := by
      rw [Params.hintOffset,Nat.mul_comm p.l]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ i.isLt) _
    have slice : (body p v).extract (p.zBytes*i.val) (p.zBytes*(i.val+1)) = field i := by
      unfold body
      rw [ByteArray.extract_extract,Nat.min_eq_left le]
    rw [← slice,decodeZ_bitUnpack p (admissible hp) _ (lengths p v).2.2.2.2.2.1 _ i.isLt,
      getElem!_pos (decodeZ p (body p v)) i.val i.isLt]
  have all := unpack_all (unpack := (BitUnpack · (p.γ₁-1) p.γ₁)) unpack
  rw [show Vector.ofFn (fun i : Fin p.l => (decodeZ p (body p v))[i.val]) =
    decodeZ p (body p v) from Vector.ofFn_getElem] at all
  dsimp only [field] at all
  unfold hints at decoded
  rw [(lengths p v).2.2.1] at decoded
  unfold ct
  simp only [Params.sigDecode,(lengths p v).2.2.1,bne_self_eq_false,Bool.false_eq_true,ite_false,
    all,decoded]
  rfl

theorem response_eq (h : RecordPins p v) (i : Nat) (hi : i < p.l) (j : Nat) (hj : j < n) :
    response p (zd p v (256*i+j)) = response p (packedZ p (body p v) i j) := by
  have eq : wires (zd p v (256*i+j)) 0 20 = wires (packedZ p (body p v) i j) 0 20 := by
    apply List.map_congr_left
    intro b hb
    rw [Nat.zero_add,h.packed i hi j hj b (List.mem_range.mp hb)]
  unfold response
  rw [eq]

theorem response_decode (hp : Wide p) (h : RecordPins p v) :
    p.zInRange ((decodeZ p (body p v)).map toRq) = true ∧
    ∀ i < p.l, ∀ j < n, value (responsePort p v i j) =
      (((decodeZ p (body p v))[i]!)[j]! : Zq).val := by
  have result := response_norm p hp (body p v) (by
    intro i hi j hj
    rw [← response_eq h i hi j hj]
    exact ⟨_,h.responses i (hi.trans_le (allocation hp).2.2.1) j hj⟩)
  refine ⟨result.1,?_⟩
  intro i hi j hj
  apply result.2 i hi j hj
  rw [← response_eq h i hi j hj]
  exact port_witness (h.responses i (hi.trans_le (allocation hp).2.2.1) j hj) (port "zc")

theorem high_encode (hp : Wide p) (h : RecordPins p v) :
    high p v = p.w1Encode (digits p v) := by
  have bits : bitlen p.wMax = 4 := by rcases hp with rfl|rfl <;> rfl
  have size : (high p v).size = p.w1Bytes := by simp [high,raw]
  apply bytesToBits_injective (size.trans (w1Encode_size p (admissible hp) _).symm)
  intro t ht
  rw [size,Params.w1Bytes,Params.wBits,bits,show n = 256 by rfl] at ht
  have hi : t/1024 < p.k := by omega
  have hj : t/4%256 < n := Nat.mod_lt _ (by decide)
  have hb := Nat.mod_lt t (by decide : 0 < 4)
  have he := pack_bit p.wMax (digits p v) _ _ _ hi hj (show t%4 < bitlen p.wMax by omega)
  rw [bits,show n*4*(t/1024)+4*(t/4%256)+t%4 = t by unfold n; omega,
    getElem!_pos (digits p v) (t/1024) hi,getElem!_pos (digits p v)[t/1024] (t/4%256) hj] at he
  simp only [digits,Vector.getElem_ofFn,Int.toNat_natCast] at he
  have copy := h.highBits _ hi _ hj _ hb
  rw [show 4*(256*(t/1024)+t/4%256)+t%4 = t by omega] at copy
  exact copy.trans he.symm

end MldsaGkr.Bridge.Sets
