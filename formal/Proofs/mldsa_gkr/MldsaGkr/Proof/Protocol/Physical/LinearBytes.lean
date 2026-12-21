import MldsaGkr.Proof.Protocol.Physical.RowPorts
import MldsaGkr.Proof.Keccak.SetsLinear.Taps

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier (ConstraintTable)
open Verifier.Sets (params tableData columnOffset portForm publicBit base iw term)
open Rows Rows.Parametric
open Profiles (Variant layout)
open Bridge.Sets (View Stack bitAt position slots streams ballStart)
open Reduction.FixedProjection (bitE)
open MldsaGkr.Reduction.RowConstraints (Wire Form)
open LeanVM.Parameters LeanVM.Protocol.Verifier
noncomputable section

variable (v : Variant)
set_option maxRecDepth 65536

open MLDSA.Spec MLDSA.Lemmas.ZEncoding
open Bridge.SignatureHash (laneByte bit slot)
open Bridge.MatrixRows (candidate byteAt Triple)
open Bridge.Sets (pickSet ballByte rateState xof state terminal)
open Keccak.SetsLinear (aligned_bit)

namespace LocalWiring
variable (x : View)

private theorem candidate_bits (t : Triple) (b : Nat) (hb : b < 23) :
    (candidate t).testBit b = (Bridge.MatrixRows.byteAt t (b/8)).toNat.testBit (b%8) := by
  have hlo : t.1.toNat < 2^8 := t.1.toNat_lt
  have hmid : t.2.1.toNat < 2^8 := t.2.1.toNat_lt
  have low : t.1.toNat + 256*t.2.1.toNat < 2^16 := by lia
  unfold candidate
  rw [Nat.add_comm _ (65536*_), Nat.testBit_two_pow_mul_add _ low]
  rw [Nat.add_comm t.1.toNat _, Nat.testBit_two_pow_mul_add _ hlo]
  by_cases h : b < 8
  · simp [h, show b < 16 by lia, Bridge.MatrixRows.byteAt, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  by_cases h' : b < 16
  · simp [h, h', Bridge.MatrixRows.byteAt, show b/8 = 1 by lia, show b%8 = b-8 by lia]
  · simp [h', Bridge.MatrixRows.byteAt, show b/8 = 2 by lia, show b%8 = b-16 by lia]
    change (t.2.2.toNat % 2^7).testBit _ = _
    rw [Nat.testBit_mod_two_pow]; simp [show b-16 < 7 by lia]

private theorem lane_bit (a : KeccakState) (j b : Nat) (hb : b < 8) :
    (laneByte a j).toNat.testBit b = bit a[j/8]! (8*(j%8)+b) := by
  simp only [laneByte, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  change ((_ % 2^8).testBit b) = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  simp [bit, hb, Nat.mod_eq_of_lt (by lia : 8*(j%8) < 64)]


theorem raw_bit (a s j : Nat) (hj : j < 8*s) :
    (BytesToBits (Bridge.Sets.raw x a s))[j]! = bitAt x (a+j) :=
  bytesFromBits_bits _ _ _ hj

theorem raw_extract (a s y t j : Nat) (hs : y ≤ t) (ht : t ≤ s) (hj : j < 8*(t-y)) :
    (BytesToBits ((Bridge.Sets.raw x a s).extract y t))[j]! = bitAt x (a+(8*y+j)) := by
  have e := bytesToBits_extract (Bridge.Sets.raw x a s) y (t-y) j
    (by rw [Bridge.Sets.raw,size_bytesFromBits]; omega) hj
  rw [Nat.add_sub_of_le hs,raw_bit _ _ _ _ (by omega)] at e
  exact e

theorem signature (r j b : Nat) (hr : r < (params v).l) (hj : j < 256) (hb : b < 20) :
    packedZ (params v) (Bridge.Sets.body (params v) x) r j b =
      bitAt x (base v 15+8*(params v).challengeBytes+20*(256*r+j)+b) := by
  let p := params v
  have lim : p.challengeBytes+640*p.l = p.hintOffset ∧ p.hintOffset ≤ p.sigBytes ∧
      base v 15 = pickSet p 1048576 2097152 ∧ p.zBits = 20 := by cases v <;> decide +kernel
  change r < p.l at hr
  change (BytesToBits ((Bridge.Sets.raw x _ p.sigBytes).extract p.challengeBytes p.hintOffset))[256*p.zBits*r+p.zBits*j+b]! = bitAt x (base v 15+8*p.challengeBytes+20*(256*r+j)+b)
  rw [lim.2.2.2,raw_extract x _ _ _ _ _ (by omega) lim.2.1 (by omega),lim.2.2.1]
  congr 1
  unfold p
  omega

theorem high (r j b : Nat) (hr : r < (params v).k) (hj : j < 256) (hb : b < 4) :
    (BytesToBits (Bridge.Sets.high (params v) x))[4*(256*r+j)+b]! =
      bitAt x (base v 17+4*(256*r+j)+b) := by
  have sz : (params v).w1Bytes = 128*(params v).k := by cases v <;> rfl
  have off : base v 17 = pickSet (params v) 2564096 4915200 := by cases v <;> rfl
  rw [Bridge.Sets.high,raw_bit _ _ _ _ (by omega),off,Nat.add_assoc]

theorem key (r j b : Nat) (hr : r < (params v).k) (hj : j < 256) (hb : b < 10) :
    Bridge.Sets.keyBit (params v) x r j b =
      bitAt x (base v 13+256+10*(256*r+j)+b) := by
  have sz : (params v).pkBytes = 32+320*(params v).k := by cases v <;> rfl
  have off : base v 13 = pickSet (params v) 2359296 4292608 := by cases v <;> rfl
  rw [Bridge.Sets.keyBit,Bridge.Sets.pk,raw_bit _ _ _ _ (by omega),off]
  congr 1
  omega

theorem hint (j b : Nat) (hj : j < (params v).ω+(params v).k) (hb : b < 8) :
    (Bridge.Sets.hints (params v) x)[j]!.toNat.testBit b =
      bitAt x (base v 15+8*(params v).hintOffset+(8*j+b)) := by
  have sz : (params v).sigBytes = (params v).hintOffset + ((params v).ω+(params v).k) := by
    cases v <;> rfl
  have off : base v 15 = pickSet (params v) 1048576 2097152 := by cases v <;> rfl
  have eq := get_bytesToBits (Bridge.Sets.hints (params v) x) (8*j+b)
    (by rw [(Bridge.Sets.lengths _ _).2.2.2.2.2.2]; omega)
  rw [show (8*j+b)/8=j by omega,show (8*j+b)%8=b by omega] at eq
  rw [←eq,Bridge.Sets.hints,(Bridge.Sets.lengths _ _).2.2.1,Bridge.Sets.sig,
    raw_extract x _ _ _ _ _ (by omega) le_rfl (by omega),off,Nat.add_assoc]

private theorem iw_bit (t l b : Nat) (hl : l < 25) (hb : b < 64) :
    bit (state (params v) x t 0)[l]! b = bitAt x (64*iw v t l+b) := by
  rw [getElem!_pos (state (params v) x t 0) _ hl]
  delta state bitAt iw
  rw [Vector.getElem_ofFn]
  simp only [Nat.mul_add_div (by decide : 0 < 64),Nat.div_eq_of_lt hb,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.mul_zero,Nat.zero_add,Nat.add_comm t]
  rfl

private theorem term_bit (e l b : Nat) (hl : l < 25) (hb : b < 64) :
    bit (terminal (params v) x e)[l]! b = bitAt x (64*term v e l+b) := by
  rw [getElem!_pos (terminal (params v) x e) _ hl]
  delta terminal bitAt term
  rw [Vector.getElem_ofFn]
  simp only [Nat.mul_add_div (by decide : 0 < 64),Nat.div_eq_of_lt hb,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt hb,Nat.add_comm (_ / 14)]
  rfl

theorem matrix (s u b : Nat) (hu : u < 336) (hb : b < 23) :
    let q := 24*(u%56)+b
    let w := if u < 280 then iw v (8*s+u/56+1) (q/64) else term v s (q/64)
    (candidate (Bridge.Sets.triple (params v) x s u)).testBit b = bitAt x (64*w+q%64) := by
  let a := 3*u+b/8
  let d := 24*(u%56)+b
  have e : a/168 = u/56 ∧ a%168/8 = d/64 ∧ 8*(a%168%8)+b%8 = d%64 := by dsimp [a,d]; omega
  have tr : Bridge.MatrixRows.byteAt (Bridge.Sets.triple (params v) x s u) (b/8) =
      xof (params v) x (fun k => 8*s+k) 6 s 168 a := by
    have h : b/8 < 3 := by omega
    dsimp only [a]
    interval_cases b/8 <;> rfl
  rw [candidate_bits _ b hb,tr,xof,lane_bit _ _ _ (by omega),e.2.1,e.2.2,rateState,e.1]
  have h : d/64 < 25 := by dsimp [d]; omega
  by_cases lt : u < 280
  · rw [ite_eq_left (by omega : u/56+1 < 6),iw_bit v x _ _ _ h (by omega)]
    simp only [lt,ite_true,d,Nat.add_assoc]
  · rw [ite_eq_right (by omega : ¬u/56+1 < 6),term_bit v x _ _ _ h (by omega)]
    simp only [lt,ite_false,d]

theorem challenge (u b : Nat) (hu : u < 264) (hb : b < 8) :
    let j := 8*u+b
    let w := if j < 1024 then iw v (slot (ballStart (params v)+1)) (1+j/64)
      else term v (streams (params v)+3) (j/64-16)
    (ballByte (params v) x (8+u)).toNat.testBit b = bitAt x (64*w+j%64) := by
  dsimp only
  delta ballByte
  rw [xof,lane_bit _ _ _ hb,rateState]
  by_cases lt : u < 128
  · rw [ite_eq_left (by omega : (8+u)/136+1 < 2),ite_eq_left (by omega : 8*u+b < 1024),
      iw_bit v x _ _ _ (by omega) (by omega)]
    congr 2
    rw [show (8+u)/136=0 by omega,show (8+u)%136/8=1+(8*u+b)/64 by omega]
    omega
  · rw [ite_eq_right (by omega : ¬(8+u)/136+1 < 2),ite_eq_right (by omega : ¬8*u+b < 1024),
      term_bit v x _ _ _ (by omega) (by omega),
      show (8+u)%136/8=(8*u+b)/64-16 by omega,show 8*((8+u)%136%8)+b=(8*u+b)%64 by omega]

theorem sign (b : Nat) (hb : b < (params v).τ) :
    Bridge.Sets.signBit (params v) x b = bitAt x (64*slot (ballStart (params v)+1)+b) := by
  have h : (params v).τ ≤ 64 := by cases v <;> decide
  rw [Bridge.Sets.signBit]
  delta ballByte
  rw [xof,lane_bit _ _ _ (by omega),rateState,
    ite_eq_left (by omega : b/8/136+1 < 2),iw_bit v x _ _ _ (by omega) (by omega)]
  rw [show b/8/136=0 by omega,show b/8%136/8=0 by omega,show 8*(b/8%136%8)+b%8=b by omega]
  delta iw
  simp

end LocalWiring
end
end MldsaGkr.Proof.Protocol.Physical
