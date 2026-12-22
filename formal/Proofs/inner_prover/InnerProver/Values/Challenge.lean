import InnerProver.Values.Streams

namespace MldsaGkr.Prover.Values
open MLDSA.Spec MldsaGkr.Lattice Inputs
open Bridge.BallPrefix

def signs (v : Array UInt8) := BytesToBits ⟨v.extract 0 8⟩
def tail (v : Array UInt8) := (v.extract 8 272).toList
def trail (v : Array UInt8) := traceAt (signs v) (tail v)
abbrev Path := State × Poly × Array IntPoly

def save (v : Array UInt8) (s : Path) (i : Nat) : Option Path := do
  let st ← place (signs v) s.1 i
  return (st,s.2.1.push v[7+st.cursor]!.toNat,s.2.2.push st.coeffs)

def path (v : Array UInt8) (t : Fin 40) :=
  (List.range' 217 t.val).foldlM (save v)
    (⟨0,tail v,Vector.replicate 256 0⟩,#[],#[Vector.replicate 256 0])

theorem ball_fold (v : Array UInt8) : ballTrace v = Prod.snd <$> path v 39 := by
  simp only [ballTrace,Std.Legacy.Range.forIn_eq_forIn_range',bind_pure_comp]
  rw [option_forIn _ _ _ (save v)]
  · rfl
  intro i st
  simp only [save,signs,bind_pure_comp,Functor.map_map]

def History (v : Array UInt8) (k : Nat) (r : Poly) (c : Array IntPoly) : Prop :=
  r.size = k ∧ c.size = k+1 ∧ ∀ t : Fin 40, t.val ≤ k →
    ∃ st, trail v t = some st ∧ c[t.val]! = st.coeffs ∧
      (0 < t.val → r[t.val-1]! = v[7+st.cursor]!.toNat)

theorem history (v : Array UInt8) (t : Fin 40) (st : State) (done : trail v t = some st) :
    ∃ r c, path v t = some (st,r,c) ∧ History v t.val r c := by
  induction t using Fin.induction generalizing st with
  | zero =>
    rw [trail,traceAt_zero] at done
    cases done
    refine ⟨_,_,rfl,rfl,rfl,?_⟩
    intro i hi
    have : i = 0 := by omega
    subst i
    exact ⟨_,rfl,rfl,by simp⟩
  | succ t ih =>
    have original := done
    rw [trail,traceAt_succ] at done
    obtain ⟨old,prev,step⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨r,c,walk,len,sz,seen⟩ := ih old prev
    simp only [Fin.val_castSucc] at len sz seen
    refine ⟨r.push v[7+st.cursor]!.toNat,c.push st.coeffs,?_,by simp [len],by simp [sz],?_⟩
    · unfold path at walk ⊢
      rw [Fin.val_castSucc] at walk
      rw [Fin.val_succ,List.range'_1_concat,List.foldlM_append,walk]
      simp [save,step]
    intro i hi
    rw [Fin.val_succ] at hi
    rw [push_read c _ i.val (by omega),sz]
    by_cases e : i = t.succ
    · subst i
      refine ⟨st,original,by simp,fun _ => ?_⟩
      simp only [Fin.val_succ,Nat.add_sub_cancel]
      rw [push_read _ _ _ (by omega),len,ite_eq_right (by omega)]
    · have ne : i.val ≠ t.val+1 := fun he => e (Fin.ext he)
      obtain ⟨u,eq,cell,rank⟩ := seen i (by omega)
      rw [ite_eq_left (by omega)]
      exact ⟨u,eq,cell,fun pos => by
        rw [push_read _ _ _ (by omega),len,ite_eq_left (by omega),rank pos]⟩

theorem cursor (v : Array UInt8) (t : Fin 40) (st : State) (done : trail v t = some st) :
    st.cursor ≤ (tail v).length ∧ st.remaining = (tail v).drop st.cursor := by
  induction t using Fin.induction generalizing st with
  | zero =>
    rw [trail,traceAt_zero] at done
    cases done; simp
  | succ t ih =>
    rw [trail,traceAt_succ] at done
    obtain ⟨old,prev,step⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨b,rem⟩ := ih old prev
    simp only [place] at step
    split at step
    · next hit =>
      cases step
      simp only [rem,List.drop_drop]
      rw [rem,List.length_drop] at hit
      exact ⟨by omega,trivial⟩
    · contradiction

theorem history_step {v : Array UInt8} {r : Poly} {c : Array IntPoly}
    (h : History v 39 r c) (t : Fin 39) :
    ∃ st, trail v t.castSucc = some st ∧
      let j := firstOffset st.remaining (217+t.val)
      j < st.remaining.length ∧ r[t.val]! = st.remaining[j]!.toNat ∧ r[t.val]! ≤ 217+t.val ∧
      c[t.val+1]! = signedSwap c[t.val]! (217+t.val) r[t.val]! (signAt (signs v) (217+t.val)) := by
  obtain ⟨st,hs,cs,_⟩ := h.2.2 t.castSucc (by omega)
  obtain ⟨u,hu,cu,ru⟩ := h.2.2 t.succ (by omega)
  obtain ⟨bound,rem⟩ := cursor _ _ _ hs
  rw [trail,traceAt_succ,← trail,hs,Option.bind_some,place] at hu
  split at hu
  · next hit =>
    cases hu
    let k := firstOffset st.remaining (217+t.val)
    have hk : k < st.remaining.length := hit
    have idx : r[t.val]! = st.remaining[k]!.toNat := by
      have rank := ru (by simp)
      change r[t.val]! = v[7+(st.cursor+(k+1))]!.toNat at rank
      rw [rank,getElem!_pos st.remaining k hk]
      have hk' := hk
      rw [rem,List.length_drop] at hk'
      simp only [tail,Array.toList_extract,List.extract,List.length_take,List.length_drop,
        Array.length_toList] at hk'
      have ok : 8+(st.cursor+k) < v.size := by omega
      rw [show 7+(st.cursor+(k+1)) = 8+(st.cursor+k) by omega,getElem!_pos v _ ok]
      simp only [rem,tail,Array.toList_extract,List.extract,List.getElem_drop,List.getElem_take,
        Array.getElem_toList]
    refine ⟨st,hs,hk,idx,?_,?_⟩
    · rw [idx,getElem!_pos st.remaining k hk]
      exact of_decide_eq_true (List.findIdx_getElem (w := hk))
    · change c[t.val]! = st.coeffs at cs
      rw [idx,cs]
      exact cu
  · contradiction

structure BallValues (ch : Bytes) (v : Array UInt8) (r : Poly) (c : Array IntPoly) : Prop where
  stream : v = bytes (shakeInit 136 (BytesToBits ch)) 272
  bytes8 : signs v = BytesToBits (signHead ch).1
  indices : tail v = prefixBytes (signHead ch).2 264
  saved : History v 39 r c
  last : c[39]! = SampleInBall ch

theorem BallValues.cells {ch v r c} (h : BallValues ch v r c) (t : Fin 40) :
    weight c[t.val]! = t.val ∧ ∀ i, Bridge.BallCells.Encodes (c[t.val]!.get i) (cell (c[t.val]!.get i)) := by
  obtain ⟨st,e,b,_⟩ := h.saved.2.2 t (by omega)
  rw [b]
  exact sb_ok _ _ _ _ e

theorem BallValues.sign {ch v r c} (h : BallValues ch v r c) (t : Fin 39) :
    signAt (signs v) (217+t.val) =
      if (v[t.val/8]!.toNat >>> (t.val%8))%2 = 1 then -1 else 1 := by
  have len : v.size = 272 := by rw [h.stream,bytes_size]
  have size : (v.extract 0 8).size = 8 := by simp [len]
  have valid : t.val/8 < 8 := by omega
  rw [signAt,show 217+t.val+τ-n = t.val by unfold τ n; omega, signs,
    MLDSA.Lemmas.ZEncoding.get_bytesToBits _ _ (by simp [ByteArray.size,size];omega),
    getElem!_pos (⟨v.extract 0 8⟩ : Bytes) _ (show _ < (v.extract 0 8).size by omega),
    getElem!_pos v (t.val/8) (by omega)]
  change (if (v.extract 0 8)[t.val/8].toNat.testBit _ then _ else _) = _
  simp [Nat.testBit]

theorem ball_done {x : Signed} {d : Decoded} (h : Accepted x d) (w : Words) :
    let v := (sponge w 19 18 2 d.challenge.data).2
    ∃ r c, ballTrace v = some (r,c) ∧ BallValues d.challenge v r c := by
  intro v
  have len : d.challenge.size = 32 := by
    rw [h.ch,ByteArray.size_extract,show (sig x).size = 2420 from x.sig.size_toArray]; rfl
  let s := shakeInit 136 (BytesToBits d.challenge)
  have vbytes : v = bytes s 272 := by
    change d.challenge.data.size = 32 at len
    exact sponge_bytes (r:=136) w 18 2 1 (by decide) rfl ⟨.inr rfl,by rw [len]; decide⟩ (by rw [len])
  have head : signs v = BytesToBits (signHead d.challenge).1 := by
    rw [signs,vbytes,take_bytes _ _ _ (by decide)]
    rfl
  have rest : tail v = prefixBytes (signHead d.challenge).2 264 := by
    rw [tail,vbytes,Array.toList_extract,bytes_eq,
      show 272 = 8+264 by rfl,prefix_add,signHead,(squeeze_parts _ _).2]
    change _ = prefixBytes (advance s 8) 264
    simp [List.extract]
  obtain ⟨st,done⟩ := h.ball
  have e : trail v 39 = some st := by rw [trail,head,rest]; exact done
  obtain ⟨r,c,walk,hist⟩ := history v 39 st e
  refine ⟨r,c,by rw [ball_fold,walk];rfl, vbytes, head, rest, hist, ?_⟩
  obtain ⟨st',e',b,_⟩ := hist.2.2 39 le_rfl
  cases Option.some.inj (e'.symm.trans e)
  exact b.trans (sampleInBall_prefix _ len _ done).symm

end MldsaGkr.Prover.Values
