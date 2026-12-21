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

private theorem high_bit : ∀ z : Fin 64, bit (2^63 : Nat).toUInt64 z = decide (z.val = 63) := by decide

private theorem short_block (m : Bytes) (q last rate : Nat) (f : Nat → UInt64) (tag : UInt64)
    (len : (BytesToBits m).size = 64*q+16) (rates : 8*rate = 64*(last+1)) (room : q < last)
    (pre : ∀ j < q, ∀ z : Fin 64, (BytesToBits m)[64*j+z.val]! = bit (f j) z)
    (post : ∀ z : Fin 64, bit tag z = if z.val < 16 then
      (BytesToBits m)[64*q+z.val]! else decide (z.val < 21)) (l : Fin 25) :
    shakeBlock rate m 0 l = if l.val < q then f l.val else if l.val = q then tag
      else if l.val = last then (2^63 : Nat).toUInt64 else 0 := by
  have size : (padded (BytesToBits m) (8*rate)).size = 8*rate := by
    rw [padded_size,len,Nat.mod_eq_of_lt (by omega : 64*q+16+6 < 8*rate),
      Nat.mod_eq_of_lt (by omega : 8*rate-(64*q+16+6) < 8*rate)]
    omega
  apply word_ext
  intro z
  rw [bit_shake,Nat.mul_zero,zero_add]
  split
  · rename_i h
    rw [padded_bit _ _ (by rw [size]; exact h),size,len]
    by_cases a : l.val < q
    · rw [ite_eq_left a,ite_eq_left (by omega : 64*l.val+z.val < 64*q+16),pre _ a]
    rw [ite_eq_right a]
    by_cases b : l.val = q
    · rw [ite_eq_left b,b,post]
      split_ifs <;> first | rfl | omega | rw [decide_eq_decide]; omega
    rw [ite_eq_right b,ite_eq_right (by omega : ¬64*l.val+z.val < 64*q+16)]
    split
    · rw [high_bit,decide_eq_decide]; omega
    · simp only [bit,UInt64.toNat_zero,Nat.zero_testBit,decide_eq_false_iff_not]
      omega
  · rw [ite_eq_right (by omega : ¬l.val < q),ite_eq_right (by omega : l.val ≠ q),
      ite_eq_right (by omega : l.val ≠ last)]
    simp [bit]

set_option maxHeartbeats 2000000
private def coords (r j : Fin 8) := IntegerToBytes j.val 1 ++ IntegerToBytes r.val 1

private theorem matrix_tag_bits : ∀ (r j : Fin 8) (z : Fin 64),
    bit ((j.val+r.val*256+31*65536).toUInt64) z =
      (if z.val < 16 then (BytesToBits (coords r j))[z.val]! else decide (z.val < 21)) := by
  have packed : ∀ (r j : Fin 8) (z : Fin 64), bit ((j.val+r.val*256+31*65536).toUInt64) z =
      (if z.val < 8 then j.val.testBit z.val else if z.val < 16 then r.val.testBit (z.val-8)
       else decide (z.val < 21)) := by decide
  intro r j z
  rw [packed]
  by_cases hz : z.val < 16
  · rw [ite_eq_left hz, coords, bits_append, read_append]
    · have size (n : Nat) : (BytesToBits (IntegerToBytes n 1)).size = 8 := by
        simp [size_bytesToBits, IntegerToBytes, ByteArray.size]
      rw [size]
      have one (n : Fin 8) (t : Nat) (ht : t < 8) :
          (BytesToBits (IntegerToBytes n.val 1))[t]! = n.val.testBit t := by
        rw [get_bytesToBits _ _ (by simpa [IntegerToBytes, ByteArray.size] using ht),
          Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]
        rw [getElem!_pos (IntegerToBytes n.val 1) 0 (by simp [IntegerToBytes, ByteArray.size])]
        simp [IntegerToBytes, ByteArray.getElem_eq_getElem_data, Nat.mod_eq_of_lt (by lia : n.val < 256)]
      by_cases lo : z.val < 8
      · simp only [lo, hz, ↓reduceIte, one _ _ lo]
      · simp only [lo, hz, ↓reduceIte, one _ _ (by lia : z.val-8 < 8)]
    · simpa [size_bytesToBits, IntegerToBytes, ByteArray.size] using hz
  · simp [hz, show ¬ z.val < 8 by lia]


variable (p : Params) (hp : Wide p) (x : View)
include hp

theorem rho_full : Full (Bridge.Sets.rho p x) 4 (fun j => x (Bridge.Sets.pickSet p 2359296 4292608/64+j)) := by
  have hl : p.pkBytes = 8*(p.pkBytes/8) := by rcases hp with rfl|rfl <;> decide
  exact (raw_full x _ (by rcases hp with rfl|rfl <;> decide) _ _ hl).take 32 4 rfl
    (by rcases hp with rfl|rfl <;> decide)

theorem seed_block (r : Fin p.k) (j : Fin p.l) (l : Fin 25) :
    shakeBlock 168 (Bridge.Sets.seed p x r j) 0 l =
      if l.val < 4 then x (Bridge.Sets.pickSet p 2359296 4292608/64+l.val)
      else if l.val = 4 then (j.val+r.val*256+31*65536).toUInt64
      else if l.val = 20 then (2^63 : Nat).toUInt64 else 0 := by
  let r' : Fin 8 := ⟨r.val,r.isLt.trans_le (by rcases hp with rfl|rfl <;> decide)⟩
  let j' : Fin 8 := ⟨j.val,j.isLt.trans_le (by rcases hp with rfl|rfl <;> decide)⟩
  have m : Bridge.Sets.seed p x r j = Bridge.Sets.rho p x ++ coords r' j' := by
    rw [Bridge.Sets.seed,ByteArray.append_assoc]; rfl
  have h := rho_full p hp x
  have s : (BytesToBits (Bridge.Sets.rho p x)).size = 256 := by rw [size_bytesToBits,h.size]
  have c : (BytesToBits (coords r' j')).size = 16 := by simp [size_bytesToBits,coords,IntegerToBytes,ByteArray.size]
  rw [m]
  refine short_block _ 4 20 168 (fun a => x (Bridge.Sets.pickSet p 2359296 4292608/64+a)) _
    (by rw [bits_append,Array.size_append,s,c]) rfl (by decide) ?_ ?_ l
  · intro a ha z
    rw [bits_append,read_append _ _ _ (by rw [s,c]; omega),ite_eq_left (by rw [s]; omega),h.atWord a ha]
  · intro z
    rw [matrix_tag_bits r' j']
    split
    · rw [bits_append,read_append _ _ _ (by rw [s,c]; omega),s,ite_eq_right (by omega : ¬64*4+z.val < 256),
        show 64*4+z.val-256=z.val by omega]
    · rfl

private theorem tail_bit (a : Nat) (_ha : a < 5) (z : Fin 64) :
    bit (x (Bridge.Sets.pickSet p 3211776 5559808/64+a)) z =
      bitAt x (Bridge.Sets.pickSet p 3211776 5559808+(64*a+z.val)) := by
  exact (aligned_bit x _ (by rcases hp with rfl|rfl <;> decide) _ _).symm

theorem mu_block (pins : Reduction.Sets.LinearBits p x) (l : Fin 25) :
    let s := Bridge.Sets.terminal p x (streams p)
    let w := fun j => x (Bridge.Sets.pickSet p 3211776 5559808/64+j)
    shakeBlock 136 (Bridge.Sets.tr p x ++ Bridge.Sets.muTail p x) 0 l =
      if l.val < 8 then s[l.val]! else if l.val < 13 then
        w (l.val-8) ^^^ (if l.val = 12 then (31*65536 : Nat).toUInt64 else 0)
      else if l.val = 16 then (2^63 : Nat).toUInt64 else 0 := by
  let t := Bridge.Sets.tr p x
  let u := Bridge.Sets.muTail p x
  let s := Bridge.Sets.terminal p x (streams p)
  let w := fun j => x (Bridge.Sets.pickSet p 3211776 5559808/64+j)
  have st : (BytesToBits t).size = 512 := by dsimp only [t]; delta Bridge.Sets.tr; rw [size_bytesToBits,firstBytes_size]
  have su : (BytesToBits u).size = 272 := by dsimp only [u]; rw [size_bytesToBits,Bridge.Sets.muTail,raw,size_bytesFromBits]
  have data (j : Nat) (z : Fin 64) (lt : 64*j+z.val < 272) :
      (BytesToBits u)[64*j+z.val]! = bit (w j) z := by
    dsimp only [u]
    rw [Bridge.Sets.muTail,raw,bytesFromBits_bits _ _ _ lt]
    exact (tail_bit p hp x j (by omega) z).symm
  have e := short_block (t++u) 12 16 136 (fun j => if j < 8 then s[j]! else w (j-8))
    (w 4 ^^^ (31*65536 : Nat).toUInt64) (by rw [bits_append,Array.size_append,st,su]) rfl (by decide)
  have pre : ∀ j < 12, ∀ z : Fin 64, (BytesToBits (t++u))[64*j+z.val]! =
      bit (if j < 8 then s[j]! else w (j-8)) z := by
    intro j hj z
    rw [bits_append,read_append _ _ _ (by rw [st,su]; omega),st]
    by_cases lt : j < 8
    · rw [ite_eq_left lt,ite_eq_left (by omega : 64*j+z.val < 512)]
      exact (first_full s).atWord _ lt _
    · rw [ite_eq_right lt,ite_eq_right (by omega : ¬64*j+z.val < 512),
        show 64*j+z.val-512=64*(j-8)+z.val by omega,data _ _ (by omega)]
  have post (z : Fin 64) : bit (w 4 ^^^ (31*65536 : Nat).toUInt64) z =
      if z.val < 16 then (BytesToBits (t++u))[64*12+z.val]! else decide (z.val < 21) := by
    have lit : ∀ i : Fin 64, bit (31*65536 : Nat).toUInt64 i = decide (16 ≤ i.val ∧ i.val < 21) := by decide
    have xor (a b : UInt64) : bit (a ^^^ b) z = (bit a z ^^ bit b z) := by simp [bit,Nat.testBit_xor]
    rw [xor,lit]
    split
    · rw [bits_append,read_append _ _ _ (by rw [st,su]; omega),st,ite_eq_right (by omega : ¬64*12+z.val < 512),
        show 64*12+z.val-512=64*4+z.val by omega,data _ _ (by omega),decide_eq_false (by omega),Bool.xor_false]
    · have zero := pins .messagePrefix (64*4+z.val) (by omega)
      rw [ite_eq_right (by omega : ¬(16 ≤ 64*4+z.val ∧ 64*4+z.val < 272)),Bool.xor_false] at zero
      rw [tail_bit p hp x 4 (by decide),zero,Bool.false_xor,decide_eq_decide]
      omega
  dsimp only
  rw [e pre post]
  split_ifs <;> first | rfl | omega | simp [w,show l.val = 12 by omega] | simp [w]

end MldsaGkr.Proof.Keccak.SetsLinear
