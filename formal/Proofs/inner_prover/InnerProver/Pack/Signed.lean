import InnerProver.Pack.Seed

namespace MldsaGkr.Prover.Pack.Dummy
open Inputs Values Bridge.RejectionPrefix Bridge.BallPrefix MLDSA.Spec
open MLDSA.Lemmas.ZEncoding

private theorem extract_eq (v u : Bytes) (off len : Nat) (h : off+len ≤ v.size)
    (hu : u.size = len) (e : ∀ i : Fin len, v[off+i.val]! = u[i.val]!) :
    v.extract off (off+len) = u := by
  have size : (v.extract off (off+len)).size = len := by rw [ByteArray.size_extract]; omega
  apply ByteArray.ext
  refine Array.ext (show (v.extract off (off+len)).size = u.size from size.trans hu.symm) ?_
  intro i hi hj
  have hi' : i < (v.extract off (off+len)).size := hi
  have il : i < len := hi'.trans_eq size
  have eq := e ⟨i,il⟩
  change v[off+i]! = u[i]! at eq
  rw [getElem!_pos _ _ (by omega),getElem!_pos _ _ (by omega)] at eq
  exact (ByteArray.getElem_extract hi').trans eq

private def signedWith (x : Nat) : Signed :=
  let tail : Vector UInt8 2388 := Vector.ofFn fun i => (x >>> (8*i.val)).toUInt8
  let a := Bridge.StatementTree.dummy
  ⟨a.pk, a.msg, a.sigPrefix ++ tail⟩

private theorem signedWith_byte (x i : Nat) (hi : i < 2420) : (sig (signedWith x))[i]! =
    if i < 32 then challenge[i]! else (x >>> (8*(i-32))).toUInt8 := by
  have hs : (sig (signedWith x)).size = 2420 := (signedWith x).sig.size_toArray
  rw [getElem!_pos _ _ (by rw [hs]; exact hi)]
  change (signedWith x).sig[i] = _
  dsimp only [signedWith]
  rw [Vector.getElem_append]
  split
  · next h => rw [getElem!_pos challenge i (by rw [ch_size]; exact h)]; rfl
  · rw [Vector.getElem_ofFn]

theorem signed_byte (i : Nat) (hi : i < 2420) : signed[i]! =
    if i < 32 then challenge[i]! else (tailBytes >>> (8*(i-32))).toUInt8 := by
  have e : padding = signedWith tailBytes := rfl
  rw [signed,e]
  exact signedWith_byte tailBytes i hi

theorem signed_extract (off len x : Nat) (h : off+len ≤ 2420)
    (e : ∀ i : Fin len, (tailBytes >>> (8*(off+i.val-32))).toUInt8 = (x >>> (8*i.val)).toUInt8)
    (lo : 32 ≤ off) : signed.extract off (off+len) = octets x len := by
  apply extract_eq _ _ _ _ (by rw [show signed.size = 2420 from padding.sig.size_toArray]; exact h)
    (size_octets ..)
  intro i
  rw [signed_byte _ (by omega),ite_eq_right (by omega),octets_get _ _ _ i.isLt,e i]

theorem ch_eq : signed.extract 0 32 = challenge := by
  apply extract_eq _ _ 0 32 (by rw [show signed.size = 2420 from padding.sig.size_toArray]; decide)
    ch_size
  intro i
  rw [Nat.zero_add,signed_byte _ (by omega),ite_eq_left i.isLt]

end MldsaGkr.Prover.Pack.Dummy
