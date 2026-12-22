import InnerProver.Pack.Hash
import InnerProver.Pack.Decode
import InnerProver.Pack.Samples
import InnerProver.Pack.Transforms

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge MLDSA.Spec MLDSA.Lemmas.ZEncoding MldsaGkr.Lattice
namespace Dummy

set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option Elab.async false

def last (m : Nat) (f : Fin 256) : Zq := word (bank m)[8]! f.val
def input (m : Nat) (f : Fin 256) : Zq := word (bank m)[0]! f.val
def w (r : Fin 4) : Rq := Vector.ofFn (input (4+r.val))

private theorem z_freq (j : Fin 4) (f : Fin 256) :
    (ev (toRq (response.get j))).get f = last j.val f := by
  have h : ∀ j : Fin 4, ∀ f : Fin 256,
      ((zVal j f : Zq).val) = word (bank j.val)[0]! f.val := by decide +kernel
  apply freq (checked (zMember j))
  intro i
  change ((toRq (response.get j))[i.val]).val = _
  rw [toRq,Vector.getElem_map]
  exact (congrArg (fun z : ℤ => (z : Zq).val) (z_eq j i)).trans (h j i)

private theorem t_freq {t : IntPolyVec k} (ht : pkDecode key = some (rho,t))
    (r : Fin 4) (f : Fin 256) :
    (ev (scaleT1 (t.get r))).get f = last (8+r.val) f := by
  have h : ∀ r : Fin 4, ∀ f : Fin 256,
      (((tVal r f * (8192 : ℤ)) : Zq).val) = word (bank (8+r.val))[0]! f.val := by decide +kernel
  apply freq (checked (tMember r))
  intro i
  change ((scaleT1 (t.get r))[i.val]).val = _
  rw [scaleT1,Vector.getElem_map]
  exact (congrArg (fun z : ℤ => ((z * (8192 : ℤ)) : Zq).val) (t_eq ht r i)).trans (h r i)

private theorem c_freq (f : Fin 256) :
    (ev (toRq (SampleInBall challenge))).get f = last 12 f := by
  obtain ⟨st,eq,c⟩ := ball_ok
  rw [BallPrefix.sampleInBall_prefix _ ch_size _ eq]
  have h : ∀ f : Fin 256, (coeff f.val : Zq).val = word (bank 12)[0]! f.val := by decide +kernel
  apply freq (checked 12)
  intro i
  change (toRq st.coeffs)[i.val].val = _
  rw [toRq,Vector.getElem_map]
  exact (congrArg (fun z : ℤ => (z : Zq).val) (c i)).trans (h i)

private theorem w_get (r : Fin 4) (i : Fin 256) : (w r).get i = input (4+r.val) i :=
  Vector.getElem_ofFn (f:=input (4+r.val)) i.isLt

private theorem w_freq (r : Fin 4) (f : Fin 256) : (ev (w r)).get f = last (4+r.val) f := by
  have h : ∀ r : Fin 4, ∀ f : Fin 256,
      (input (4+r.val) f).val = word (bank (4+r.val))[0]! f.val := by decide +kernel
  apply freq (checked (wMember r))
  intro i
  rw [w_get]
  exact h r i

def term (r : Fin 4) (f : Fin 256) (j : Fin 4) : Zq :=
  (word matrix[4*r.val+j.val]! f.val : Zq) * last j.val f

private theorem pw (r : Fin 4) (f : Fin 256) :
    last (4+r.val) f = (∑ j, term r f j) - last 12 f * last (8+r.val) f := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  revert f
  fin_cases r <;> as_aux_lemma => decide +kernel

private theorem w_eq {t : IntPolyVec k} (ht : pkDecode key = some (rho,t)) (r : Fin 4) :
    (wApprox rho challenge response t).get r = w r := by
  apply Function.LeftInverse.injective (f:=ev) (g:=coefficientsFromSamples) (fun a => (ev_inverse a).2)
  apply Vector.ext
  intro f hf
  let i : Fin 256 := ⟨f,hf⟩
  refine (fips_frequency rho challenge response t r i).trans ?_
  change _ = (ev (w r)).get i
  rw [w_freq,pw,c_freq,t_freq ht]
  apply congrArg (fun v : Zq => v - last 12 i * last (8+r.val) i)
  apply Finset.sum_congr rfl
  intro j _
  rw [z_freq,term,← sample (matrix_checked r j),ZMod.natCast_zmod_val]

private theorem digit_ok (r : Fin 4) (f : Fin 256) :
    (UseHint (hintMap.testBit (256*r.val+f.val)) (input (4+r.val) f)).toNat =
    chunk digits 6 (256*r.val+f.val) := by
  revert f
  fin_cases r <;> as_aux_lemma => decide +kernel

private theorem encoded {t : IntPolyVec k} (ht : pkDecode key = some (rho,t)) :
    let d : Decoded := ⟨rho,t,challenge,response,asHint⟩
    w1Encode d.high = octets digits 768 := by
  intro d
  have high (r : Fin 4) (f : Fin 256) :
      ((d.high.get r).get f).toNat = chunk digits 6 (256*r.val+f.val) := by
    rw [d.high_get]
    change (UseHint (asHint[r.val][f.val]) (((wApprox rho challenge response t).get r).get f)).toNat = _
    rw [w_eq ht]
    rw [w_get,asHint,Vector.getElem_ofFn,Vector.getElem_ofFn]
    exact digit_ok r f
  apply bytesToBits_injective (by rw [digits_size,size_octets])
  intro i hi
  rw [digits_size] at hi
  let r := i/1536
  let f := i/6%256
  let b := i%6
  have hr : r < 4 := by dsimp [r]; omega
  have hf : f < 256 := by dsimp [f]; omega
  have hb : b < 6 := by dsimp [b]; omega
  rw [Rows.Packing.w1_bits,octets_bit _ _ _ hi,show i = 6*(256*r+f)+b by dsimp [r,f,b]; omega,
    Rows.Packing.get_bit _ _ _ _ hr hf hb,getElem!_pos _ r hr,getElem!_pos _ f hf]
  exact (congrArg (fun a : Nat => a.testBit b) (high ⟨r,hr⟩ ⟨f,hf⟩)).trans
    (chunk_bit digits 6 (256*r+f) b hb)

end Dummy
open Dummy

theorem padding_capped : capped padding := by
  refine ⟨fun r j => hits (matrix_checked r j), ?_⟩
  change ∃ st, BallPrefix.ballPrefix (signed.extract 0 32) = some st
  rw [ch_eq]
  obtain ⟨st,h,_⟩ := ball_ok
  exact ⟨st,h⟩

theorem padding_valid : valid padding := by
  obtain ⟨t,ht,_⟩ := pkDecode_shape key padding.pk.size_toArray
  have h : pkDecode key = some (rho,t) := ht
  change verify key (BytesToBits (msg padding)) .empty signed = true
  rw [verify_empty_ctx key (msg padding) padding.msg.size_toArray,verifyInternal_eq_wApprox _ _ _ _ _ _ _ _ h signature]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true Dummy.norm,beq_iff_eq.mpr ?_⟩
  let d : Decoded := ⟨rho,t,challenge,response,asHint⟩
  change challenge = SHAKE256 (SHAKE256Bits (BytesToBits (SHAKE256 key 64) ++
    (BytesToBits (IntegerToBytes 0 1 ++ IntegerToBytes 0 1) ++ BytesToBits (msg padding))) 64 ++
    w1Encode d.high) 32
  have hd : w1Encode d.high = octets digits 768 := encoded h
  rw [format_mu,hd]
  exact hash_ok

end MldsaGkr.Prover.Pack
