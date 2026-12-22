import InnerProver.Values.Position

namespace MldsaGkr.Prover.Values
open MLDSA.Spec Inputs Bridge.BallPrefix

-- The second projection of the challenge counter row, including the padded bytes after the 264 draws.
def scCount (v : Array UInt8) : Nat → Nat
  | 0 => 0
  | j+1 => let k := scCount v j
           k + (decide (k < 39 ∧ (v.getD (8+j) 255).toNat ≤ 217+k)).toNat

theorem sc_next (x : Signed) (p : Position) (j : Nat) :
    (row x p .sc j (scCount p.ball j)).2 = scCount p.ball (j+1) := by
  rw [scCount]; rfl

theorem sc_bound (v : Array UInt8) (j : Nat) : scCount v j ≤ 39 := by
  induction j with
  | zero => rw [scCount]; decide
  | succ j ih =>
    rw [scCount]
    by_cases h : scCount v j < 39 ∧ (v.getD (8+j) 255).toNat ≤ 217+scCount v j <;>
      simp only [h,and_self,decide_true,decide_false,Bool.toNat_true,Bool.toNat_false] <;> omega

private theorem sc_read {v : Array UInt8} {t : Fin 40} {st : State}
    (done : trail v t = some st) (j : Nat) (hj : j < st.remaining.length) :
    v.getD (8+(st.cursor+j)) 255 = st.remaining[j] := by
  obtain ⟨_,rem⟩ := cursor v t st done
  rw [rem] at hj
  simp only [tail,Array.toList_extract,List.extract,List.length_drop,List.length_take,Array.length_toList] at hj
  have b : 8+(st.cursor+j) < v.size := by omega
  simp only [rem,tail,Array.toList_extract,List.extract,List.getElem_drop,List.getElem_take,
    Array.getElem_toList,Array.getD,b,↓reduceDIte]; rfl

private theorem waiting {v : Array UInt8} {t : Fin 39} {st : State}
    (done : trail v t.castSucc = some st) (base : scCount v st.cursor = t.val)
    (j : Nat) (hj : j ≤ firstOffset st.remaining (217+t.val)) :
    scCount v (st.cursor+j) = t.val := by
  induction j with
  | zero => exact base
  | succ j ih =>
    have lt : j < firstOffset st.remaining (217+t.val) := hj
    have miss := List.not_of_lt_findIdx lt
    rw [Nat.add_succ,scCount,ih (by omega),sc_read done j (lt_of_lt_of_le lt List.findIdx_le_length)]
    simp [of_decide_eq_false miss]

theorem sc_cursor {v : Array UInt8} (t : Fin 40) (st : State) (done : trail v t = some st) :
    scCount v st.cursor = t.val := by
  induction t using Fin.induction generalizing st with
  | zero =>
    rw [trail,traceAt_zero] at done
    cases done
    rfl
  | succ t ih =>
    rw [trail,traceAt_succ,← trail] at done
    obtain ⟨prev,eq,step⟩ := Option.bind_eq_some_iff.mp done
    simp only [place] at step
    split at step
    · next hit =>
      cases step
      let k := firstOffset prev.remaining (217+t.val)
      change scCount v (prev.cursor+(k+1)) = t.val+1
      rw [Nat.add_succ,scCount,waiting eq (ih _ eq) k le_rfl, sc_read eq k hit]
      simp [t.isLt]
      exact of_decide_eq_true (List.findIdx_getElem (w := hit))
    · contradiction

theorem BallValues.choice {ch v r c} (h : BallValues ch v r c) (t : Fin 39) :
    ∃ j < 264, scCount v j = t.val ∧ (v.getD (8+j) 255).toNat = r[t.val]! ∧
      r[t.val]! ≤ 217+t.val ∧ scCount v (j+1) = t.val+1 := by
  obtain ⟨st,step,hit,idx,le,_⟩ := history_step h.saved t
  let k := firstOffset st.remaining (217+t.val)
  have atHit := waiting step (sc_cursor _ _ step) k le_rfl
  have value : (v.getD (8+(st.cursor+k)) 255).toNat = r[t.val]! := by
    rw [sc_read step k hit,idx,getElem!_pos st.remaining k hit]
  refine ⟨st.cursor+k,?_,atHit,value,le,?_⟩
  · obtain ⟨bound,rem⟩ := cursor _ _ _ step
    have size := congrArg List.length rem
    rw [List.length_drop] at size
    have len : (tail v).length = 264 := by rw [h.indices,length_prefixBytes]
    unfold k
    omega
  · rw [scCount,atHit,value]
    simp [t.isLt,le]

theorem BallValues.full {ch v r c} (h : BallValues ch v r c) (j : Nat) (hj : 264 ≤ j) :
    scCount v j = 39 := by
  obtain ⟨st,eq,_⟩ := h.saved.2.2 39 le_rfl
  have bound := (cursor _ _ _ eq).1
  rw [h.indices,length_prefixBytes] at bound
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_trans bound hj)
  clear hj
  induction k with
  | zero => exact sc_cursor 39 st eq
  | succ k ih =>
    rw [Nat.add_succ,scCount,ih]
    simp

end MldsaGkr.Prover.Values
