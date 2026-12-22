import InnerProver.Values.Counter
import InnerProver.Values.Ranks
import InnerProver.Support.Rounding

namespace MldsaGkr.Prover.Values
open MLDSA.Spec Inputs MldsaGkr.Lattice Bridge MLDSA.Lemmas.Parametric.Hints

theorem trace_input (p : Rq) (f : Fin 256) :
    ((trace p).layers[0]!)[f.val]! = (p.get f).val := by
  rw [show (trace p).layers[0]! = _ from trace_layer p 0,layer_get,stage_zero]

private theorem split_flags (k e m : Nat) (bound : k ≤ 8380416) (ep : e ≤ 1) (em : m ≤ 1) :
    let a := k + e*2^24 + m*2^25
    a < 2^26 ∧ a % 2^24 = k ∧ a / 2^24 % 2 = e ∧ a / 2^25 = m := by
  dsimp only
  omega

private theorem packed_eq (b : Butterfly) :
    packed b = b.quotient + b.ep.toNat*2^24 + b.em.toNat*2^25 := by
  unfold packed
  rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq]

theorem trace_flags (p : Rq) (h : Fin 8) (j : Fin 128) :
    let a := ((trace p).aux[h.val]!)[j.val]!
    let b := atRow (stages p h.castSucc) h j
    a < 2^26 ∧ a % 2^24 = b.quotient ∧ a / 2^24 % 2 = b.ep.toNat ∧ a / 2^25 = b.em.toNat := by
  have read : ((trace p).aux[h.val]!)[j.val]! = flags p h j := by simp [trace,getElem!_pos]
  rw [read,flags,packed_eq]
  obtain ⟨_,_,_,lt,_,_,ep,em,_,_⟩ := (butterfly_ok p h j).1
  exact split_flags _ _ _ lt ep em

theorem RecordValues.z_input {x ws p d} (h : RecordValues x ws p d) (i : Fin 4) (f : Fin 256) :
    let z := (p.z.get i).get f
    |z| ≤ 130993 ∧ 79 ≤ (γ₁:ℤ)-z ∧ (γ₁:ℤ)-z ≤ 262065 ∧
    (((p.transforms[i.val]!.layers[0]!)[f.val]! : Nat) : ℤ) = zd z := by
  obtain ⟨bound,lo,hi,_,_,_,eq⟩ := h.fips.zRange i f
  have start : p.transforms[i.val]! = trace (toRq (d.z.get i)) := h.bank.src.z i
  rw [h.z,start,trace_input]
  exact ⟨bound,lo,hi,eq⟩

theorem RecordValues.t_input {x ws p d} (h : RecordValues x ws p d) (i : Fin 4) (f : Fin 256) :
    (((p.transforms[8+i.val]!.layers[0]!)[f.val]! : Nat) : ℤ) = 8192*(d.t1.get i).get f := by
  have start : p.transforms[8+i.val]! = trace (scaleT1 (d.t1.get i)) := h.bank.src.t i
  rw [start,trace_input]
  exact (h.fips.tRange i f).2.2.2.2

theorem RecordValues.c_input {x ws p d} (h : RecordValues x ws p d) (f : Fin 256) :
    (p.transforms[12]!.layers[0]!)[f.val]! =
      MLDSA.Lemmas.ZEncoding.bitValue (Bridge.BallCells.inputBit (cell (p.cells[39]!.get f))) 23 := by
  have start : p.transforms[12]! = trace (toRq (SampleInBall d.challenge)) := h.bank.src.c
  rw [start,trace_input,← h.ball.last]
  change ((toRq p.cells[39]!)[f.val]).val = _
  rw [toRq,Vector.getElem_map]
  exact (sb_word ((h.ball.cells 39).2 f)).symm

theorem RecordValues.rounding {x ws p d} (h : RecordValues x ws p d) (i : Fin 4) (f : Fin 256) :
    let r := ((wApprox d.rho d.challenge d.z d.t1).get i).get f
    let u := (p.hints.get i).get f
    let y := (d.high.get i).get f
    (p.transforms[4+i.val]!.layers[0]!)[f.val]! = r.val ∧ y = UseHint u r ∧
    0 ≤ y ∧ y < 44 ∧ Rows.RDRow r u y := by
  have start : p.transforms[4+i.val]! = trace (d.w i) := h.bank.w i i.isLt
  rw [start,trace_input,h.hints,d.w_fips,d.high_get]
  exact ⟨rfl,rfl,(MLDSA.Lemmas.Parametric.useHint_range p44 admissible44 _ _).1,
    (MLDSA.Lemmas.Parametric.useHint_range p44 admissible44 _ _).2,(Rows.rd_iff ..).2 rfl⟩

theorem RecordValues.digit {x ws p d} (h : RecordValues x ws p d)
    (i : Fin k) (f : Fin n) (b : Fin 6) :
    (BytesToBits ⟨p.digits⟩)[6*(256*i.val+f.val)+b.val]! =
      ((d.high.get i).get f).toNat.testBit b.val := by
  rw [h.digits]
  change (BytesToBits (w1Encode d.high))[_]! = _
  rw [Rows.Packing.w1_bits,Rows.Packing.get_bit _ _ _ _ i.isLt f.isLt b.isLt,
    getElem!_pos d.high i.val i.isLt,getElem!_pos d.high[i.val] f.val f.isLt]
  rfl

theorem RecordValues.pointwise {x ws p d} (h : RecordValues x ws p d) (i : Fin 4) (f : Fin 256) :
    let K := p.quotients[i.val*256+f.val]!
    let Y := (p.transforms[4+i.val]!.layers[8]!)[f.val]!
    1 ≤ K ∧ K ≤ 41902077 ∧ K < 2^26 ∧ Y < q ∧
    diff p.matrix p.transforms i.val f.val - Y - ((K:ℤ)-q)*q = 0 := by
  have start : p.transforms[4+i.val]! = trace (d.w i) := h.bank.w i i.isLt
  have src : Sources d p.transforms := h.bank.src
  obtain ⟨lo,hi,fit,eq⟩ := quotient_ok h.bank i f
  rw [start,trace_last,diff_eq h.fips h.matrix src]
  exact ⟨lo,hi,fit,stage_bound _ 8 f,eq⟩

-- Specialize Bridge/Records.extract_byte to the 80 slot bytes and four endpoints.
theorem hint_byte (x : Signed) (j : Nat) (hj : j < 84) :
    ((sig x).extract 2336 2420)[j]! = x.sig[2336+j]! := by
  have len : ((sig x).extract 2336 2420).size = 84 := by
    rw [ByteArray.size_extract,show (sig x).size = 2420 from x.sig.size_toArray]; rfl
  rw [getElem!_pos _ j (by rw [len]; exact hj),ByteArray.getElem_extract,
    getElem!_pos x.sig _ (by omega)]
  rfl

theorem RecordValues.hint_rows {x ws p d} (h : RecordValues x ws p d) :
    let a := (sig x).extract 2336 2420
    (∀ i < 4, endpoint 80 a (i+1) = x.sig[2416+i]!.toNat ∧
      Row 80 a (endpoint 80 a i) (endpoint 80 a (i+1)) ∧
      positions p.hints i = MLDSA.Lemmas.Parametric.Hints.indices 80 a i) ∧
    ∀ j, endpoint 80 a 4 ≤ j → j < 80 → x.sig[2336+j]! = 0 := by
  obtain ⟨⟨_,rows,pad⟩,idx⟩ := h.fips.indices
  rw [show p44.ω = 80 by rfl,show p44.k = 4 by rfl] at pad
  dsimp only
  rw [h.hints]
  constructor
  · intro i hi
    refine ⟨?_,rows i hi,idx i hi⟩
    rw [endpoint,hint_byte _ _ (by omega),← Nat.add_assoc]
  · intro j lo hi
    rw [← hint_byte _ j (by omega)]
    rw [pad j lo hi]

end MldsaGkr.Prover.Values
