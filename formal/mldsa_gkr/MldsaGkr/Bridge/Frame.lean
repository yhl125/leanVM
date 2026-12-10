import MldsaGkr.Lattice.Core
import MLDSA.Lemmas.ZEncoding.Decode

namespace MldsaGkr.Bridge
open MldsaGkr.Lattice MLDSA.Spec MLDSA.Lemmas.ZEncoding

theorem verifyInternal_eq_wApprox (pk : PublicKey) (msg : Message) (sig : Signature)
    (ρ ctilde : Bytes) (z : IntPolyVec l) (t1 : IntPolyVec k) (h : Hint)
    (hp : pkDecode pk = some (ρ, t1)) (hs : sigDecode sig = some (ctilde, z, h)) :
    verifyInternal pk msg sig =
      (let mu := SHAKE256Bits (BytesToBits (SHAKE256 pk 64) ++ msg) 64
       let w1 := h.zipWith (fun hi wi => hi.zipWith UseHint wi) (wApprox ρ ctilde z t1)
       vectorInfinityNorm (z.map toRq) < γ₁ - β && ctilde == SHAKE256 (mu ++ w1Encode w1) (lambda/4)) := by
  simp only [verifyInternal, hp, hs, wApprox]
  rfl

theorem verify_empty_ctx (pk : PublicKey) (M : Bytes) (_hM : M.size = 32) (sig : Signature) :
    verify pk (BytesToBits M) ByteArray.empty sig =
      verifyInternal pk (BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes 0 1) ++ BytesToBits M) sig := by
  simp [verify]

private theorem mapM_blocks {m : Nat} {α β : Type} {fields : Fin m → α} {unpack : α → Option β} {out : Fin m → β}
    (h : ∀ i, unpack (fields i) = some (out i)) :
    (Vector.ofFn fields).mapM unpack = some (Vector.ofFn out) := by
  have mapped {γ : Type} (f : Fin m → γ) : (Vector.ofFn id).map f = Vector.ofFn f := by
    rw [Vector.map_ofFn]; rfl
  rw [← mapped fields, Vector.mapM_map, show unpack ∘ fields = fun i => some (out i) from funext h]
  exact (Vector.mapM_pure (m := Option) out).trans (congrArg some (mapped out))

theorem pkDecode_shape (pk : PublicKey) (hpk : pk.size = 1312) :
    ∃ t1, pkDecode pk = some (pk.extract 0 32, t1) ∧ ∀ i : Fin k,
      SimpleBitUnpack ((pk.extract 32 1312).extract (320*i.val) (320*(i.val+1))) 1023 =
        some (t1.get i) := by
  let block (i : Fin k) := pk.extract (32+320*i.val) (32+320*(i.val+1))
  let poly (i : Fin k) := (SimpleBitUnpack (block i) 1023).getD default
  have unpack (i : Fin k) : SimpleBitUnpack (block i) 1023 = some (poly i) := by
    have hi : i.val < 4 := i.isLt
    have size : (block i).size = 320 := by simp only [block, ByteArray.size_extract, hpk]; lia
    simp [poly, SimpleBitUnpack, size, show bitlen 1023 = 10 by decide]
  refine ⟨Vector.ofFn poly, ?_, ?_⟩
  · have decoded := mapM_blocks (unpack := (SimpleBitUnpack · 1023)) unpack
    dsimp only [block] at decoded
    simp [pkDecode, hpk, show 32+k*320 = 1312 by decide, decoded]
  · intro i
    have hi : i.val < 4 := i.isLt
    simpa only [ByteArray.extract_extract, Nat.min_eq_left (show 32+320*(i.val+1) ≤ 1312 by lia),
      show (Vector.ofFn poly).get i = poly i from Vector.getElem_ofFn i.isLt] using unpack i

theorem sigDecode_shape (sig : Signature) (hs : sig.size = 2420)
    (ctilde : Bytes) (z : IntPolyVec l) (h : Hint) :
    sigDecode sig = some (ctilde, z, h) ↔
      ctilde = sig.extract 0 32 ∧
      (∀ i : Fin l, BitUnpack ((sig.extract 32 2336).extract (576*i.val) (576*(i.val+1)))
        (γ₁-1) γ₁ = some z[i.val]) ∧ HintBitUnpack (sig.extract 2336 2420) = some h := by
  let body := sig.extract 32 2336
  let block (i : Fin l) := sig.extract (32+576*i.val) (32+576*(i.val+1))
  have size : body.size = l*576 := by simp [body, ByteArray.size_extract, hs, l]
  have slice (i : Fin l) : body.extract (576*i.val) (576*(i.val+1)) = block i := by
    have hi : i.val < 4 := i.isLt
    simp [body, block, ByteArray.extract_extract, Nat.min_eq_left (show 32+576*(i.val+1) ≤ 2336 by lia)]
  have unpack (i : Fin l) : BitUnpack (block i) (γ₁-1) γ₁ = some (decodeZ body)[i.val] := by
    simpa only [slice, getElem!_pos (decodeZ body) i.val i.isLt] using decodeZ_bitUnpack body size i i.isLt
  have decoded := mapM_blocks (unpack := (BitUnpack · (γ₁-1) γ₁)) unpack
  rw [show Vector.ofFn (fun i => (decodeZ body)[i.val]) = decodeZ body from Vector.ofFn_getElem] at decoded
  have shape : sigDecode sig = (fun hint => (sig.extract 0 32, decodeZ body, hint)) <$>
      HintBitUnpack (sig.extract 2336 2420) := by
    dsimp only [block] at decoded
    simp [sigDecode, hs, show 2336+ω+k = 2420 by decide, show lambda/4 = 32 by decide,
      show 32+l*576 = 2336 by decide, decoded]
    cases HintBitUnpack (sig.extract 2336 2420) <;> rfl
  rw [shape]
  change _ ↔ _ ∧ (∀ i : Fin l, BitUnpack (body.extract _ _) _ _ = _) ∧ _
  simp only [slice, unpack, Option.some.injEq]
  have ext : (∀ i : Fin l, (decodeZ body)[i.val] = z[i.val]) ↔ decodeZ body = z :=
    ⟨fun he => Vector.ext fun i hi => he ⟨i, hi⟩, fun he i => he ▸ rfl⟩
  rw [ext]
  cases eq : HintBitUnpack (sig.extract 2336 2420) <;> simp [eq_comm]

end MldsaGkr.Bridge
