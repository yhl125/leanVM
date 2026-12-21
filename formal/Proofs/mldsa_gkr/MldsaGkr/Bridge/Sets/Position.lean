import MldsaGkr.Bridge.Sets.Graphs
import MldsaGkr.Bridge.Sets.Transcript

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Lattice.Parametric
open MLDSA.Lemmas.Parametric (decodeZ)
open MldsaGkr.Rows (value port)
open MldsaGkr.Rows.Parametric (Wide word rounding_iff)
open MldsaGkr.Lattice (inputPoly)

variable {p : Params} {v : View} {P : Nat} {g : Stack P}

theorem input_at (p : Params) (v : View) (m : Member p) (k : Fin 256) :
    (inputPoly (trace p v m))[k.val] = (bitValue (startBit p v m k) 23 : Zq) := by
  rw [inputPoly,Vector.getElem_ofFn]
  change ((bitValue (startBit p v m k) 23 : Int) : Zq) = _
  rw [Int.cast_natCast]

theorem z_input (hp : Wide p) (pins : RecordPins p v) (j : Fin p.l) :
    inputPoly (trace p v (z p j)) = toRq ((decodeZ p (body p v)).get j) := by
  apply Vector.ext
  intro k hk
  have val := (response_decode hp pins).2 j.val j.isLt k hk
  rw [getElem!_pos (decodeZ p (body p v)) j.val j.isLt,
    getElem!_pos (decodeZ p (body p v))[j.val] k hk] at val
  have bound : value (responsePort p v j.val k) < 2^23 := by
    let : NeZero q := ⟨by decide⟩
    rw [val]
    exact (ZMod.val_lt _).trans (by decide : q < 2^23)
  have src : startBit p v (z p j) ⟨k,hk⟩ = (value (responsePort p v j.val k)).testBit := by
    funext b
    simp only [startBit,z,j.isLt,ite_true]
  rw [input_at p v (z p j) ⟨k,hk⟩,src,bitValue_of_testBit _ _ bound,val,ZMod.natCast_zmod_val,
    toRq,Vector.getElem_map]
  rfl

theorem w_input (r : Fin p.k) (k : Fin 256) :
    trace p v (w p r) 0 k = residue p v (row p r k) := by
  have src : startBit p v (w p r) k = rd p v (256*r.val+k.val) := by
    funext b
    simp only [startBit,w, Nat.not_lt.mpr (Nat.le_add_right p.l r.val),ite_false,
      ite_eq_left (Nat.add_lt_add_left r.isLt p.l),Nat.add_sub_cancel_left]
  change (bitValue (startBit p v (w p r) k) 23 : Int) = _
  simp only [src,row,residue,word,Nat.zero_add,Nat.add_comm k.val]

theorem t_input (r : Fin p.k) :
    inputPoly (trace p v (t p r)) = scaleT1 ((keyPolys p v).get r) := by
  apply Vector.ext
  intro k hk
  let f := bitValue (keyBit p v r.val k) 10
  have bound : f < 1024 := bitValue_lt _ _
  have raw : bitValue (startBit p v (t p r) ⟨k,hk⟩) 23 = f * 2^13 := by
    apply Eq.trans _ (bitValue_of_testBit _ 23 (by omega : f*2^13 < 2^23))
    apply bitValue_congr
    intro b hb
    simp only [startBit,t,ite_eq_right (by omega : ¬p.l+p.k+r.val < p.l),
      ite_eq_right (by omega : ¬p.l+p.k+r.val < p.l+p.k),
      ite_eq_left (by omega : p.l+p.k+r.val < p.l+2*p.k),Nat.add_sub_cancel_left,
      Nat.testBit_mul_two_pow]
    by_cases low : b < 13
    · simp [low, Nat.not_le.mpr low]
    · simp [low,Nat.le_of_not_gt low,f,bitValue_testBit _ _ _ (by omega : b-13 < 10)]
  rw [input_at p v (t p r) ⟨k,hk⟩, raw, scaleT1, Vector.getElem_map]
  have eq : (keyPolys p v).get r =
      Vector.ofFn (fun j : Fin n => (bitValue (keyBit p v r.val j.val) 10 : Int)) :=
    Vector.getElem_ofFn r.isLt
  rw [eq,Vector.getElem_ofFn,Nat.cast_mul,Int.cast_natCast]
  rfl

theorem c_input (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g) (i : Fin P)
    (rounds : Rounds p (position g i)) (s : Samplers p (position g i)) :
    let v := position g i
    inputPoly (trace p v (c p)) = toRq (p.SampleInBall (ct p v)) := by
  apply Vector.ext
  intro k hk
  let v := position g i
  have src : startBit p v (c p) ⟨k,hk⟩ = signed p v ⟨k,hk⟩ := by
    funext b
    simp only [startBit,c,Fin.val_last,ite_eq_right (by omega : ¬p.l+2*p.k < p.l),
      ite_eq_right (by omega : ¬p.l+2*p.k < p.l+p.k),lt_self_iff_false,ite_false]
  rw [input_at p v (c p) ⟨k,hk⟩,src,toRq,Vector.getElem_map]
  exact challenge_input hp cap prod i rounds s ⟨k,hk⟩

def approx (p : Params) (v : View) :=
  wApprox p (rho p v) (ct p v) (decodeZ p (body p v)) (keyPolys p v)

structure PositionGood (p : Params) (v : View) : Prop where
  rounds : Rounds p v
  sampler : Samplers p v
  record : RecordPins p v
  hint : HintPins p v
  gates : Graphs p v
  transcript : Transcript p v

theorem coefficients (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g) (i : Fin P)
    (h : PositionGood p (position g i)) :
    let v := position g i
    digits p v = (flags p v).zipWith (fun a b => a.zipWith p.UseHint b) (approx p v) := by
  let v := position g i
  obtain ⟨bfEq,pwEq⟩ := graph_equations p v hp h.gates
  have eq := lattice_core p _ _ _ _ _ _ (residue p v) (rho p v) (ct p v)
    (decodeZ p (body p v)) (keyPolys p v) bfEq pwEq (z_input hp h.record) w_input t_input
    (c_input hp cap prod i h.rounds h.sampler) (fun r j =>
      (matrix_input hp cap prod i h.rounds h.sampler r j).2)
  apply Vector.ext
  intro r hr
  apply Vector.ext
  intro j hj
  have cell := eq ⟨r,hr⟩ ⟨j,hj⟩
  simp only [row,residue,Int.cast_natCast,Nat.add_comm j] at cell
  have digitEq := ((rounding_iff p hp (rd p v (256*r+j)) (digit p v r j)).mp
    (port_witness (h.record.roundingRows r (hr.trans_le (allocation hp).2.2.2) j hj) (fun ps => (value (port "digit" ps) : Int)))).2.2.2.2.1
  rw [cell] at digitEq
  simp only [digits,flags,Vector.getElem_ofFn,Vector.getElem_zipWith]
  exact digitEq

theorem verify_position (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g) (i : Fin P)
    (h : PositionGood p (position g i)) :
    let v := position g i
    p.verifyInternal (pk p v) (formatted (message p v)) (sig p v) = true := by
  let v := position g i
  have sigEq := signature_decode hp (hint_decode hp cap prod i h.hint)
  have check := signature_hash hp h.rounds h.transcript h.record
  rw [coefficients hp cap prod i h] at check
  have bytes : (ct p v == SHAKE256 (SHAKE256Bits
      (BytesToBits (SHAKE256 (pk p v) 64) ++ formatted (message p v)) 64 ++
      p.w1Encode ((flags p v).zipWith (fun a b => a.zipWith p.UseHint b) (approx p v)))
      p.challengeBytes) = true :=
    (beq_iff_eq (α := Array UInt8)).mpr (congrArg ByteArray.data check)
  dsimp only
  rw [Params.verifyInternal_eq_core]
  simp only [Params.verifyInternalCore, key_decode, sigEq]
  exact Bool.and_eq_true_iff.mpr ⟨(response_decode hp h.record).1,bytes⟩

end MldsaGkr.Bridge.Sets
