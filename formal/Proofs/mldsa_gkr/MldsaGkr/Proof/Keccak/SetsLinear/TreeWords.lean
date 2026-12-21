import MldsaGkr.Proof.Keccak.SetsLinear.Absorb

namespace MldsaGkr.Proof.Keccak.SetsLinear
open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open MldsaGkr.Bridge
open Bridge.Sets (View raw bitAt position Stack slots streams)
open Bridge.SignatureHash (bit padded fold_bits padded_bit padded_size read_append bits_append firstBytes
  firstBytes_size firstBytes_bits slot)
open Reduction.Sets (shakeBlock zeroState)
open Rows.Parametric (Wide)
open Profiles (Variant)
open Proof.Sets (variant params_variant)

set_option maxRecDepth 16384

open Bridge.Sets (pickSet trCount chCount ballStart leafStart nodeStart terminal state out)
open Verifier.Sets (params base term iw)

open StatementHeap (byteLE)
open StatementTree (Wire Digest le32)
open StatementLeaf (pack_octets pack_congr octet pad pad_byte rateWord)

theorem byte_octet (w : UInt64) (k : Nat) (hk : k < 8) : byteLE w k = octet w k := by
  have e := StatementHeap.byte_pack (octet w) k hk
  change byteLE (StatementLeaf.packLE (octet w)) k = _ at e
  rwa [pack_octets] at e

structure Words (a : Wire) (q : Nat) (f : Nat → UInt64) : Prop where
  size : a.size = 8*q
  atByte : ∀ j < q, ∀ k < 8, a[8*j+k]! = byteLE (f j) k

theorem Full.words {m : Bytes} {q : Nat} {f : Nat → UInt64} (h : Full m q f) :
    Words m.data q f := ⟨h.size, fun j hj k hk => (h.octet j hj k hk).trans (byte_octet _ _ hk).symm⟩

theorem Words.append {m m' : Wire} {q q' : Nat} {f g : Nat → UInt64}
    (h : Words m q f) (h' : Words m' q' g) :
    Words (m++m') (q+q') (fun j => if j < q then f j else g (j-q)) := by
  refine ⟨by rw [Array.size_append,h.size,h'.size,Nat.mul_add],fun j hj k hk => ?_⟩
  rw [read_append _ _ _ (by rw [h.size,h'.size]; omega),h.size]
  split <;> rename_i lt
  · rw [ite_eq_left (by omega : j < q),h.atByte _ (by omega) k hk]
  · rw [ite_eq_right (by omega : ¬j < q),show 8*j+k-8*q = 8*(j-q)+k by omega,
      h'.atByte _ (by omega) k hk]

theorem digest_words (w : Nat → UInt64) :
    Words (StatementHeap.digestBytes w).toArray 4 w := by
  refine ⟨by simp,fun j hj k hk => ?_⟩
  rw [getElem!_pos (StatementHeap.digestBytes w).toArray _ (by simp; omega)]
  simp [StatementHeap.digestBytes,show (8*j+k)/8 = j by omega,show (8*j+k)%8=k by omega]

theorem pair_words (a b : Nat) (ha : a < 2^32) :
    Words (le32 a ++ le32 b).toArray 1 (fun _ => (a+b*2^32).toUInt64) := by
  refine ⟨rfl,fun j hj k hk => ?_⟩
  have e : (le32 a ++ le32 b).toArray[8*j+k]! =
      if k < 4 then (a / 256^k).toUInt8 else (b / 256^(k-4)).toUInt8 := by
    have : j = 0 := by omega
    subst j
    interval_cases k <;> simp <;> rfl
  rw [e]
  apply UInt8.toNat_inj.mp
  interval_cases k <;>
    simp [byteLE, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      UInt64.toNat_ofNat', UInt8.toNat_ofNat'] <;> omega

def treeValue (q : Nat) (f : Nat → UInt64) (b l : Nat) :=
  let j := 17*b+l
  (if j < q then f j else 0) ^^^
    ((if j = q then 1 else 0) + (if b = q/17 ∧ l = 16 then 2^63 else 0) : Nat).toUInt64

private theorem pad_ends (k : Nat) (hk : k < 8) (a b : Prop) [Decidable a] [Decidable b] :
    byteLE (((if a then 1 else 0) + (if b then 2^63 else 0) : Nat).toUInt64) k =
    if a ∧ k=0 then 1 else if b ∧ k=7 then 128 else 0 := by
  by_cases x : a <;> by_cases y : b <;> interval_cases k <;> simp only [x,y,ite_true,ite_false,
    true_and,false_and] <;> decide

theorem Words.block {m : Wire} {q : Nat} {f : Nat → UInt64}
    (h : Words m q f) (b : Nat) (hb : b ≤ q/17) (l : Fin 25) :
    Reduction.Sets.treeBlock m b l = if l.val < 17 then treeValue q f b l.val else 0 := by
  have size : (pad m).size = 136*(q/17+1) := by
    simp only [pad,Array.size_set!,Array.size_append,Array.size_replicate,h.size]
    omega
  have room : m.size+1 < 136*(q/17+1) := by rw [h.size]; omega
  delta Reduction.Sets.treeBlock
  split
  · rename_i hl
    rw [rateWord]
    refine (pack_congr (g := octet _) ?_).trans (pack_octets _)
    intro k hk
    rw [←byte_octet _ _ hk,pad_byte m size room _ (by omega),h.size]
    delta treeValue
    dsimp only
    have eq : 136*b+8*l.val+k=8*(17*b+l.val)+k := by omega
    rw [eq]
    by_cases ht : 17*b+l.val < q
    · rw [ite_eq_left ht,ite_eq_left (by omega : 8*(17*b+l.val)+k < 8*q),h.atByte _ ht k hk,
        ite_eq_right (by omega : 17*b+l.val ≠ q),ite_eq_right (by omega : ¬(b = q/17 ∧ l.val=16))]
      simp
    · rw [ite_eq_right ht,ite_eq_right (by omega : ¬8*(17*b+l.val)+k < 8*q),UInt64.zero_xor,
        pad_ends k hk]
      split_ifs <;> first | rfl | omega
  · rfl

end MldsaGkr.Proof.Keccak.SetsLinear
