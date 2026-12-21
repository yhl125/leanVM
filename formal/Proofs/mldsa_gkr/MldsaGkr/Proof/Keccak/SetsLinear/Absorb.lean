import MldsaGkr.Proof.Keccak.SetsLinear.Keccak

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

theorem word_ext {a b : UInt64} (h : ∀ z : Fin 64, bit a z = bit b z) : a = b :=
  UInt64.toBitVec_inj.mp (BitVec.eq_of_getLsbD_eq (fun k hk => h ⟨k,hk⟩))

theorem aligned_bit (x : View) (a : Nat) (ha : a%64 = 0) (w : Nat) (z : Fin 64) :
    bitAt x (a+(64*w+z.val)) = bit (x (a/64+w)) z := by
  delta bitAt
  rw [show (a+(64*w+z.val))/64 = a/64+w by omega,
    show (a+(64*w+z.val))%64 = z.val by omega]
  rfl

structure Full (m : Bytes) (q : Nat) (f : Nat → UInt64) : Prop where
  size : m.size = 8*q
  atWord : ∀ j < q, ∀ z : Fin 64, (BytesToBits m)[64*j+z.val]! = bit (f j) z

theorem raw_full (x : View) (a : Nat) (ha : a%64 = 0) (s q : Nat) (hs : s = 8*q) :
    Full (raw x a s) q (fun j => x (a/64+j)) := by
  refine ⟨by rw [raw,size_bytesFromBits,hs], fun j hj z => ?_⟩
  rw [raw,bytesFromBits_bits _ _ _ (by omega),aligned_bit x a ha]

theorem Full.take {m : Bytes} {q : Nat} {f : Nat → UInt64} (h : Full m q f)
    (s k : Nat) (hs : s = 8*k) (hk : k ≤ q) : Full (m.extract 0 s) k f := by
  refine ⟨by rw [ByteArray.size_extract,h.size]; omega, fun j hj z => ?_⟩
  have e := bytesToBits_extract m 0 s (64*j+z.val) (by rw [h.size]; omega) (by omega)
  simpa only [Nat.zero_add,Nat.mul_zero] using e.trans (by simpa only [Nat.zero_add,Nat.mul_zero] using h.atWord j (by omega) z)

theorem Full.append {m m' : Bytes} {q q' : Nat} {f g : Nat → UInt64}
    (h : Full m q f) (h' : Full m' q' g) :
    Full (m++m') (q+q') (fun j => if j < q then f j else g (j-q)) := by
  refine ⟨by simp [h.size,h'.size,Nat.mul_add],fun j hj z => ?_⟩
  rw [bits_append,read_append _ _ _ (by rw [size_bytesToBits,size_bytesToBits,h.size,h'.size]; omega),
    size_bytesToBits,h.size]
  split <;> rename_i lt
  · rw [ite_eq_left (by omega : j < q),h.atWord _ (by omega)]
  · rw [ite_eq_right (by omega : ¬j < q),show 64*j+z.val-8*(8*q) = 64*(j-q)+z.val by omega,
      h'.atWord _ (by omega)]

theorem first_full (a : KeccakState) : Full (firstBytes a 64) 8 (fun j => a[j]!) := by
  refine ⟨firstBytes_size ..,fun j hj z => ?_⟩
  rw [firstBytes_bits _ _ _ (by omega),show (64*j+z.val)/64 = j by omega,
    show (64*j+z.val)%64=z.val by omega]

theorem Full.octet {m : Bytes} {q : Nat} {f : Nat → UInt64} (h : Full m q f)
    (j : Nat) (hj : j < q) (k : Nat) (hk : k < 8) :
    m.data[8*j+k]! = StatementLeaf.octet (f j) k := by
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro z hz
  have e := h.atWord j hj ⟨8*k+z,by omega⟩
  simp only [get_bytesToBits _ _ (by rw [h.size]; omega : 64*j+(8*k+z) < 8*m.size),
    show (64*j+(8*k+z))/8 = 8*j+k by omega, show (64*j+(8*k+z))%8=z by omega,
    getElem!_pos m (8*j+k) (by rw [h.size]; omega),ByteArray.getElem_eq_getElem_data] at e
  rw [getElem!_pos m.data (8*j+k) (by change _ < m.size; rw [h.size]; omega)]
  simp only [StatementLeaf.octet,BitVec.getLsbD_extractLsb',decide_eq_true hz,Bool.true_and]
  exact e

theorem Full.pack {m : Bytes} {q : Nat} {f : Nat → UInt64} (h : Full m q f)
    (j : Nat) (hj : j < q) :
    StatementHeap.packLE (fun k => m[8*j+k]!) = f j := by
  apply Eq.trans _ (StatementLeaf.pack_octets _)
  apply StatementLeaf.pack_congr
  intro k hk
  have e := h.octet j hj k hk
  have lt : 8*j+k < m.size := by rw [h.size]; omega
  rw [getElem!_pos m _ lt,ByteArray.getElem_eq_getElem_data]
  rwa [getElem!_pos m.data _ lt] at e

theorem bit_shake (m : Bytes) (r b : Nat) (l : Fin 25) (z : Fin 64) :
    bit (shakeBlock r m b l) z =
    if 64*l.val+z.val < 8*r then (padded (BytesToBits m) (8*r))[8*r*b+(64*l.val+z.val)]!
    else false := by
  simp only [shakeBlock,Bridge.Sets.shakeMix,fold_bits,zeroState,Vector.getElem_replicate]
  simp [bit]

def padWord (j q b l : Nat) : UInt64 :=
  ((if j = q then 31 else 0) + (if b = q/17 ∧ l = 16 then 2^63 else 0) : Nat).toUInt64

private theorem pad_bits (a b : Prop) [Decidable a] [Decidable b] (z : Fin 64) :
    bit (((if a then 31 else 0) + (if b then 2^63 else 0) : Nat).toUInt64) z =
      decide ((a ∧ z.val < 5) ∨ (b ∧ z.val = 63)) := by
  by_cases x : a <;> by_cases y : b <;> simp only [x,y,ite_false,ite_true,false_and,true_and,
    or_false,false_or] <;> revert z <;> decide

theorem full_block {m : Bytes} {q : Nat} {f : Nat → UInt64} (h : Full m q f)
    (b : Nat) (hb : b ≤ q/17) (l : Fin 25) :
    let j := 17*b+l.val
    shakeBlock 136 m b l = if l.val < 17 then
      (if j < q then f j else 0) ^^^ padWord j q b l.val else 0 := by
  dsimp only
  have size : (padded (BytesToBits m) 1088).size = 1088*(q/17+1) := by
    rw [padded_size,size_bytesToBits,h.size]
    omega
  apply word_ext
  intro z
  rw [bit_shake]
  change (if 64*l.val+z.val < 1088 then (padded (BytesToBits m) 1088)[1088*b+(64*l.val+z.val)]! else false) = _
  by_cases hl : l.val < 17
  · rw [ite_eq_left (by omega : 64*l.val+z.val < 1088),ite_eq_left hl,
      padded_bit _ _ (by rw [size]; omega),size_bytesToBits,h.size,size]
    have xor (x y : UInt64) : bit (x ^^^ y) z = (bit x z ^^ bit y z) := by simp [bit,Nat.testBit_xor]
    rw [xor,padWord,pad_bits]
    by_cases lt : 17*b+l.val < q
    · rw [ite_eq_left lt,ite_eq_left (by omega : 1088*b+(64*l.val+z.val) < 8*(8*q)),
        show 1088*b+(64*l.val+z.val) = 64*(17*b+l.val)+z.val by omega,h.atWord _ lt,
        decide_eq_false (by omega),Bool.xor_false]
    · rw [ite_eq_right lt,ite_eq_right (by omega : ¬1088*b+(64*l.val+z.val) < 8*(8*q)),
        show bit 0 z = false by simp [bit],Bool.false_xor,decide_eq_decide]
      omega
  · rw [ite_eq_right hl,ite_eq_right (by omega : ¬64*l.val+z.val < 1088)]
    simp [bit]

end MldsaGkr.Proof.Keccak.SetsLinear
