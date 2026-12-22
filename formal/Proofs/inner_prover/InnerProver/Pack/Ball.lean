import InnerProver.Pack.Matrix

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Lemmas.ZEncoding
open MatrixBinding

theorem sc_mono (v : Array UInt8) : Monotone (scCount v) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [scCount]
  exact Nat.le_add_right ..

variable {m : Nat} {g : Records.Stack (2^m)} {i : Fin (2^m)}
  {x : Signed} {p : Position} {d : Decoded} {w : Words}

theorem sc_hit (h : RecordValues x w p d) (j : Nat) (hj : scCount p.ball j < 39)
    (step : scCount p.ball (j+1) = scCount p.ball j+1) :
    trialByte p j = p.ranks[scCount p.ball j]! := by
  obtain ⟨k,_,eq,v,_,next⟩ := h.ball.choice ⟨scCount p.ball j,hj⟩
  simp only at eq next
  have e : j = k := by
    rcases lt_trichotomy j k with a|a|a
    · have := sc_mono p.ball (show j+1 ≤ k from a)
      omega
    · exact a
    · have := sc_mono p.ball (show k+1 ≤ j from a)
      omega
  rw [← e] at v
  exact v

def bWord (p : Position) (i : Fin (2^m)) (j : Nat) := PhysicalProducts.encode p.ranks[j]! j 0 2 i.val

namespace Layout

theorem sj_event (h : Layout g i x p d) (j : Nat) (hj : j < 39) :
    PhysicalProducts.emit g i .sj j = some (bWord p i j) := by
  obtain ⟨_,v⟩ := h.values
  have idx : BallChoices.sjIndex (wordView g) i j = rank p j := by
    apply bit_of _ (rank_lt v j)
    intro b hb
    unfold BallChoices.sjCol
    rw [raw_plane _ _ (by omega)]
    have e : MatrixRows.plane g i (2752896+64*b+j) = (selection p j).testBit b :=
      h.primary .sj j b (by change j < 64; omega) (by change b < 11; omega)
    rw [e,(selection_bits v j).2,ite_eq_left hb]
  simp only [PhysicalProducts.emit,PhysicalProducts.Table.mask,decide_eq_true hj,ite_true,
    idx,rank_eq v j hj,bWord]

theorem sc_event (h : Layout g i x p d) (j : Nat) (hj : j < 264) :
    let a := scCount p.ball j
    PhysicalProducts.emit g i .sc j =
      if BallChoices.eligible a (trialByte p j) then
        some (PhysicalProducts.encode (trialByte p j) a 0 2 i.val) else none := by
  intro a
  obtain ⟨val,num,active,_⟩ := h.sc_fields j (by omega)
  unfold BallChoices.indexByte at val
  unfold BallChoices.counter at num
  simp only [PhysicalProducts.emit,PhysicalProducts.Table.mask,decide_eq_true hj,ite_true,sc_col,
    active,val,num,a]

theorem ball_events (h : Layout g i x p d) : events g i .sc = events g i .sj := by
  obtain ⟨_,v⟩ := h.values
  unfold events PhysicalProducts.Table.size
  rw [truncate 512 264 (by decide) _ (by intro j lo _; simp [PhysicalProducts.emit,
        PhysicalProducts.Table.mask,Nat.not_lt.mpr lo]),
    truncate 64 39 (by decide) _ (by intro j lo _; simp [PhysicalProducts.emit,
        PhysicalProducts.Table.mask,Nat.not_lt.mpr lo])]
  rw [collect 264 _ (bWord p i) (scCount p.ball) rfl ?_,v.ball.full _ le_rfl]
  · exact (List.filterMap_eq_map_iff_forall_eq_some.mpr
      (fun j hj => h.sj_event j (List.mem_range.mp hj))).symm
  intro j hj
  let a := scCount p.ball j
  have next : scCount p.ball (j+1) = a + (BallChoices.eligible a (trialByte p j)).toNat := by
    rw [scCount]; rfl
  rw [h.sc_event j hj]
  by_cases hit : BallChoices.eligible a (trialByte p j) = true
  · have step : scCount p.ball (j+1) = a+1 := by rw [next,hit]; rfl
    have eq := sc_hit v j (of_decide_eq_true hit).1 step
    right
    refine ⟨?_,step⟩
    rw [ite_eq_left hit,eq]; rfl
  left
  rw [ite_eq_right hit,next,Bool.eq_false_iff.mpr hit]
  exact ⟨rfl,rfl⟩

end Layout

end MldsaGkr.Prover.Pack
