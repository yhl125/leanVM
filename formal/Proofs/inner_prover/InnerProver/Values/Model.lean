import InnerProver.Inputs.All
import InnerProver.Values.Network
import InnerProver.Values.Ball
import InnerProver.Support.Hint
import MLDSA.Lemmas.ZEncoding.Norm
import MldsaGkr.Lattice.Core

namespace MldsaGkr.Prover
open Bridge.RejectionPrefix Bridge.BallPrefix

def valid (x : Signed) : Prop :=
  MLDSA.Spec.verify ⟨x.pk.toArray⟩ (MLDSA.Spec.BytesToBits ⟨x.msg.toArray⟩)
    ByteArray.empty ⟨x.sig.toArray⟩ = true

def capped (x : Signed) : Prop :=
  let pk : ByteArray := ⟨x.pk.toArray⟩
  let sig : ByteArray := ⟨x.sig.toArray⟩
  (∀ r j : Fin 4, 256 ≤ (acceptedPrefix (matrixStream (pk.extract 0 32) r j) 336).length) ∧
  (∃ st, ballPrefix (sig.extract 0 32) = some st)

namespace Values
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MLDSA.Lemmas.Parametric.Hints MldsaGkr.Lattice Bridge

-- Frequency.fips_frequency and Record.Decoded, using the lattice model.
theorem fips_frequency (rho ch : Bytes) (z : IntPolyVec l) (t1 : IntPolyVec k)
    (r : Fin 4) (f : Fin 256) :
    (ev ((wApprox rho ch z t1).get r)).get f =
      (∑ j : Fin 4, (samples rho r j).get f * (ev (toRq (z.get j))).get f) -
      (ev (toRq (SampleInBall ch))).get f * (ev (scaleT1 (t1.get r))).get f :=
  approx_frequency rho ch z t1 r f

structure Decoded where
  rho : Bytes
  t1 : IntPolyVec k
  challenge : Bytes
  z : IntPolyVec l
  hints : Hint

def Decoded.a (d : Decoded) (r : Fin 4) (f : Fin 256) (j : Fin 4) :=
  ((samples d.rho r j).get f).val
def Decoded.zWord (d : Decoded) (f : Fin 256) (j : Fin 4) := frequency (toRq (d.z.get j)) f
def Decoded.cWord (d : Decoded) (f : Fin 256) := frequency (toRq (SampleInBall d.challenge)) f
def Decoded.tWord (d : Decoded) (r : Fin 4) (f : Fin 256) := frequency (scaleT1 (d.t1.get r)) f
def Decoded.pw (d : Decoded) (r : Fin 4) (f : Fin 256) :=
  pointwise (d.a r f) (d.zWord f) (d.cWord f) (d.tWord r f)
def Decoded.y (d : Decoded) (r : Fin 4) : Rq := Vector.ofFn fun f => ((d.pw r f).Y : Zq)
def Decoded.w (d : Decoded) (r : Fin 4) := coefficientsFromSamples (d.y r)

theorem Decoded.pw_ok (d : Decoded) (r : Fin 4) (f : Fin 256) : (d.pw r f).OK :=
  pointwise_ok _ _ _ _ (fun _ => ZMod.val_lt _) (fun _ => stage_bound ..) (stage_bound ..) (stage_bound ..)

theorem Decoded.w_frequency (d : Decoded) (r : Fin 4) (f : Fin 256) :
    frequency (d.w r) f = (d.pw r f).Y := by
  rw [Decoded.w, (inverse_ok (d.y r) f).2]
  change ((Vector.ofFn _)[f.val] : Zq).val = _
  rw [Vector.getElem_ofFn, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (d.pw_ok r f).2.2.2.2.1

/-- Identify the chosen integer rounding input with the coefficient in line 9 of the FIPS model. -/
theorem Decoded.w_fips (d : Decoded) (r : Fin 4) :
    d.w r = (wApprox d.rho d.challenge d.z d.t1).get r := by
  have freqs : d.y r = ev ((wApprox d.rho d.challenge d.z d.t1).get r) := by
    apply Vector.ext
    intro i hi
    let f : Fin 256 := ⟨i,hi⟩
    change ((Vector.ofFn _)[i] : Zq) = (ev _).get f
    rw [Vector.getElem_ofFn, fips_frequency]
    have zero := (d.pw_ok r f).2.2.2.2.2
    have eq := congrArg (fun x : ℤ => (x : Zq)) zero
    push_cast at eq
    simp only [ZMod.natCast_self, mul_zero, sub_zero] at eq
    have s : ((d.pw r f).S : Zq) =
        (∑ j, (samples d.rho r j).get f * (ev (toRq (d.z.get j))).get f) -
        (ev (toRq (SampleInBall d.challenge))).get f * (ev (scaleT1 (d.t1.get r))).get f := by
      unfold Decoded.pw pointwise
      push_cast
      simp only [Decoded.a, Decoded.zWord, Decoded.cWord, Decoded.tWord, frequency_eq,
        ZMod.natCast_zmod_val]
    exact (sub_eq_zero.mp eq).symm.trans s
  exact (congrArg coefficientsFromSamples freqs).trans (ev_inverse _).2

private theorem decoded_t1_bound (block : Bytes) (p : IntPoly)
    (dec : SimpleBitUnpack block 1023 = some p) (f : Fin 256) :
    0 ≤ p.get f ∧ p.get f ≤ 1023 := by
  simp only [SimpleBitUnpack, show bitlen 1023 = 10 by decide] at dec
  split at dec
  · contradiction
  · obtain rfl := Option.some.inj dec
    change 0 ≤ (Vector.ofFn _)[f.val] ∧ (Vector.ofFn _)[f.val] ≤ (1023 : ℤ)
    simp only [Vector.getElem_ofFn]
    have endEq : (f.val+1)*10 = f.val*10+10 := by omega
    rw [endEq, bitsToInteger_eq]
    have b := bitValue_lt (fun i => (((BytesToBits block).extract (f.val*10) (f.val*10+10))[i]!))
      (((BytesToBits block).extract (f.val*10) (f.val*10+10)).size)
    have size : ((BytesToBits block).extract (f.val*10) (f.val*10+10)).size ≤ 10 := by
      simp only [Array.size_extract]; omega
    have pow := Nat.pow_le_pow_right (by decide : 0 < 2) size
    exact ⟨Int.natCast_nonneg _, (Int.ofNat_le (n := 1023)).mpr (by omega)⟩

def RawZ (sig : Signature) (d : Decoded) : Prop :=
  ∀ (j : Fin l) (f : Fin n),
    (γ₁ : ℤ) - (d.z.get j).get f =
      (bitValue (fun b => (BytesToBits (sig.extract 32 2336))[4608*j.val+18*f.val+b]!) 18 : ℤ)

def Decoded.high (d : Decoded) :=
  d.hints.zipWith (fun hi wi => hi.zipWith UseHint wi) (wApprox d.rho d.challenge d.z d.t1)

def pk (x : Signed) : Bytes := ⟨x.pk.toArray⟩
def sig (x : Signed) : Bytes := ⟨x.sig.toArray⟩
def msg (x : Signed) : Bytes := ⟨x.msg.toArray⟩

structure Accepted (x : Signed) (d : Decoded) : Prop where
  key : pkDecode (pk x) = some (d.rho,d.t1)
  fields : sigDecode (sig x) = some (d.challenge,d.z,d.hints)
  rho : d.rho = (pk x).extract 0 32
  ch : d.challenge = (sig x).extract 0 32
  norm : vectorInfinityNorm (d.z.map toRq) < γ₁-β
  hash : d.challenge = SHAKE256 (SHAKE256 (SHAKE256 (pk x) 64 ++ ⟨#[0,0]⟩ ++ msg x) 64 ++ w1Encode d.high) 32
  matrix : ∀ r j : Fin 4, 256 ≤ (acceptedPrefix (matrixStream d.rho r j) 336).length
  ball : ∃ st, ballPrefix d.challenge = some st
  indices : let y := (sig x).extract 2336 2420
            MLDSA.Lemmas.Parametric.Canonical p44 y ∧ ∀ i < 4, positions d.hints i = MLDSA.Lemmas.Parametric.Hints.indices 80 y i
  raw : RawZ (sig x) d
  zRange : ∀ j f, let z := (d.z.get j).get f
    |z| ≤ 130993 ∧ 79 ≤ (γ₁:ℤ)-z ∧ (γ₁:ℤ)-z ≤ 262065 ∧ zd z = z % q ∧ 0 ≤ zd z ∧ zd z < q ∧
      (((toRq (d.z.get j)).get f).val : ℤ) = zd z
  tRange : ∀ r f, let x := (d.t1.get r).get f
    0 ≤ x ∧ x ≤ 1023 ∧ 0 ≤ 2^13*x ∧ 2^13*x ≤ (q:ℤ)-1 ∧
    (((scaleT1 (d.t1.get r)).get f).val : ℤ) = 8192*x

-- Record.rows_complete, with the actual decoded fields and the Verify hash guard retained.
theorem format_mu (a b : Bytes) :
    SHAKE256Bits (BytesToBits a ++ (BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes 0 1) ++ BytesToBits b)) 64 =
    SHAKE256 (a ++ ⟨#[0,0]⟩ ++ b) 64 := by
  rw [show IntegerToBytes 0 1 ++ IntegerToBytes 0 1 = (⟨#[0,0]⟩ : Bytes) by decide +kernel,
    SHAKE256, SignatureHash.bits_append, SignatureHash.bits_append, Array.append_assoc]

set_option maxHeartbeats 600000 in
theorem accepted (x : Signed) (hv : valid x) (hc : capped x) : ∃ d, Accepted x d := by
  have pkLen : (pk x).size = 1312 := x.pk.size_toArray
  have sigLen : (sig x).size = 2420 := x.sig.size_toArray
  have len : (msg x).size = 32 := x.msg.size_toArray
  change verify (pk x) (BytesToBits (msg x)) .empty (sig x) = true at hv
  rw [verify_empty_ctx _ _ len] at hv
  obtain ⟨t1, hp, blocks⟩ := pkDecode_shape _ pkLen
  cases hs : sigDecode (sig x) with
  | none => simp [verifyInternal, hp, hs] at hv
  | some fields =>
    obtain ⟨ch,z,hints⟩ := fields
    rw [verifyInternal_eq_wApprox _ _ _ _ _ _ _ _ hp hs] at hv
    obtain ⟨norm,hash⟩ := Bool.and_eq_true_iff.mp hv
    have hnorm := of_decide_eq_true norm
    obtain ⟨rfl,zBlocks,hint⟩ := (sigDecode_shape _ sigLen _ _ _).mp hs
    let body := (sig x).extract 32 2336
    have bodyLen : body.size = l*576 := by simp [body, ByteArray.size_extract, sigLen, l]
    have same : z = decodeZ body := by
      apply Vector.ext
      intro i hi
      exact Option.some.inj ((zBlocks ⟨i,hi⟩).symm.trans
        (by simpa [getElem!_pos, hi] using decodeZ_bitUnpack body bodyLen i hi))
    refine ⟨⟨_, t1, _, z, hints⟩, hp, hs, rfl, rfl, hnorm, ?_, hc.1, hc.2, ?_, ?_, ?_, ?_⟩
    · have hh := eq_of_beq hash
      rw [format_mu, show lambda/4 = 32 by decide] at hh
      exact hh
    · rw [HintBitUnpack_eq_p44] at hint
      obtain ⟨can,eq⟩ := (MLDSA.Lemmas.Parametric.hint_unpacked _ admissible44 _ _).mp hint
      refine ⟨can, ?_⟩
      intro i hi
      exact (congrArg (fun u => positions u i) eq.symm).trans
        (positions_eq p44.ω p44.k _ can.2.1 i hi)
    · intro j f
      have raw := get_decodeZ body j.val f.val j.isLt f.isLt
      rw [← same, getElem!_pos z j.val j.isLt, getElem!_pos z[j.val] f.val f.isLt] at raw
      change (γ₁ : ℤ) - z[j.val][f.val] = _
      rw [raw]; exact sub_sub_cancel _ _
    · intro j f
      have bound := (residue_norm_iff_coeff_bound z (same ▸ decodeZ_inRange body)).mp hnorm
        j j.isLt f f.isLt
      rw [getElem!_pos z j.val j.isLt, getElem!_pos z[j.val] f.val f.isLt] at bound
      obtain ⟨lo, hi, eq, canLo, canHi⟩ := zd_ok _ bound
      refine ⟨bound, lo, hi, eq, canLo, canHi, ?_⟩
      change (((toRq (z.get j))[f.val]).val : ℤ) = _
      rw [toRq, Vector.getElem_map, ZMod.val_intCast]
      exact eq.symm
    · intro r f
      obtain ⟨lo,hi⟩ := decoded_t1_bound _ _ (blocks r) f
      obtain ⟨lower,upper⟩ := t1_ok _ lo hi
      refine ⟨lo, hi, lower, upper, ?_⟩
      change (((scaleT1 (t1.get r))[f.val]).val : ℤ) = _
      rw [scaleT1, Vector.getElem_map]
      change ((((t1.get r).get f : Zq)*((8192 : ℤ) : Zq)).val : ℤ) = _
      rw [← Int.cast_mul, ZMod.val_intCast]
      rw [mul_comm, Int.emod_eq_of_lt (by omega) (by omega)]

end Values
end MldsaGkr.Prover
