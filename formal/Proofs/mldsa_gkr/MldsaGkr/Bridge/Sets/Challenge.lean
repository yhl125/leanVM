import MldsaGkr.Bridge.Sets.Ranks

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MLDSA.Lemmas.Parametric MLDSA.Lemmas.ZEncoding Rows.Parametric

variable {p : Params} {P : Nat} {g : Stack P} {v : View}

def coeff (x : Cell) : Int := (x.1.toNat : Int) - x.2.toNat

def grid (p : Params) (v : View) (r : Nat) := (ballState p (ct p v) r).2
def hits (p : Params) (v : View) (r : Nat) :=
  sampleIndex (ballState p (ct p v) r).1 (256-p.τ+r)

theorem after_hit (hp : Wide p) (r : Nat) {a : Nat} {s : ShakeStream}
    (hit : hits p v r = (a,s)) :
    ballState p (ct p v) (r+1) = (s, place (grid p v r) (256-p.τ+r) a
      (signValue (BytesToBits (signHead (ct p v)).1) r)) := by
  have step : ballState p (ct p v) (r+1) = ballStep p.τ (BytesToBits (signHead (ct p v)).1)
      (ballState p (ct p v) r) (256-p.τ+r) := by
    simp only [ballState,List.range'_1_concat,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  have tau : p.τ ≤ 256 := by rcases hp with rfl|rfl <;> decide
  rw [step,ballStep,show 256-p.τ+r+p.τ-n = r by unfold n; omega]
  unfold hits at hit
  rw [hit]
  rfl

-- While a rank is pending, discarding a byte leaves exactly the same unbounded search.
theorem pending (hp : Wide p) (rounds : Rounds p v) (h : Samplers p v)
    (u : Nat) (hu : u ≤ 264) (lt : count p v u < p.τ) :
    hits p v (count p v u) = sampleIndex (cursor p v u) (256-p.τ+count p v u) := by
  induction u with
  | zero =>
    have start : count p v 0 = 0 := by unfold count; rfl
    rw [start]
    change sampleIndex ((initial p v).squeeze 8).2 _ = _
    rw [(squeeze_cursor _ _).2]
    unfold cursor
    rfl
  | succ u ih =>
    obtain ⟨_,on,step,_⟩ := count_step hp h u hu
    have l : count p v u < p.τ := by omega
    have search := ih (by omega) l
    rw [sampleIndex_step, cursor_byte hp rounds h u hu, ← cursor_succ] at search
    by_cases hit : ballOn p v u
    · rw [ite_eq_left (on.mp hit).2] at search
      rw [step,ite_eq_left hit,hits,after_hit hp _ search]
    · have miss : ¬sampleByte p v u ≤ 256-p.τ+count p v u := fun le => hit (on.mpr ⟨l,le⟩)
      rw [ite_eq_right miss] at search
      rw [step,ite_eq_right hit,Nat.add_zero]
      exact search

theorem sparse_copy (hp : Wide p) (h : Samplers p v) (r : Nat) (hr : r < p.τ) (k : Fin 256) :
    let j := index (sj p v r)
    coeff (current (sb p v (r+1) k)) =
      if j.val = k.val then (if sj p v r 8 then -1 else 1)
      else if 256-p.τ+r = k.val then coeff (current (sb p v r j))
      else coeff (current (sb p v r k)) := by
  let row (x : Fin 256) := sparse_step p r (sj p v r) x _ (h.sparse r (hr.trans (allocation hp).2.1) x)
  rw [h.update r hr k, (row k).2, (row (index (sj p v r))).1 rfl]
  dsimp only
  simp only [hr,true_and,Fin.ext_iff]
  split
  · cases sj p v r 8 <;> rfl
  · split <;> rfl

theorem trace_cells (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g) (i : Fin P)
    (rounds : Rounds p (position g i)) (h : Samplers p (position g i)) (u : Nat)
    (hu : u ≤ 264) (k : Fin 256) :
    let v := position g i
    coeff (current (sb p v (count p v u) k)) = (grid p v (count p v u))[k.val] := by
  dsimp only
  let v := position g i
  induction u generalizing k with
  | zero =>
    rw [show count p v 0 = 0 by unfold count; rfl, h.zero]
    exact (Vector.getElem_replicate k.isLt).symm
  | succ u ih =>
    obtain ⟨_,on,step,_⟩ := count_step hp h u hu
    rw [step]
    by_cases hit : ballOn p v u
    · rw [ite_eq_left hit]
      let r := count p v u
      obtain ⟨lt,le⟩ := on.mp hit
      have search := pending hp rounds h u (by omega) lt
      rw [sampleIndex_step,cursor_byte hp rounds h u hu,ite_eq_left le] at search
      have placed := after_hit hp _ search
      have idx : sampleByte p v u = (index (sj p v r)).val := by
        rw [show r = rank p v u from count_rank h _ hu]
        exact (ball_match hp cap prod i ⟨u,hu⟩ hit).2
      rw [sparse_copy hp h r lt k,show grid p v (r+1) = _ from congrArg Prod.snd placed]
      dsimp only
      rw [idx,sign_eq hp rounds h r lt]
      rw [place,Vector.getElem_set! (show k.val < n from k.isLt),
        Vector.getElem_set! (show k.val < n from k.isLt),
        getElem!_pos (grid p v r) (index (sj p v r)).val (show (index (sj p v r)).val < n from
          (index (sj p v r)).isLt)]
      rw [ih (by omega) (index (sj p v r)), ih (by omega) k]
    · rw [ite_eq_right hit,Nat.add_zero]
      exact ih (by omega) k

def signed (p : Params) (v : View) (k : Fin 256) :=
  signedBits (current (sb p v p.τ k))

theorem challenge_input (hp : Wide p) (cap : P ≤ 2^24) (prod : Products p g)
    (i : Fin P) (rounds : Rounds p (position g i)) (h : Samplers p (position g i)) (k : Fin 256) :
    let v := position g i
    (bitValue (signed p v k) 23 : Zq) = ((p.SampleInBall (ct p v))[k.val] : Zq) := by
  have result := trace_cells hp cap prod i rounds h 264 le_rfl k
  dsimp only at result ⊢
  rw [complete_count hp cap prod i h] at result
  rw [sampleInBall_eq p (admissible hp)]
  have b := sparse_range p _ _ (fun r hr => h.sparse r (hr.trans_lt (allocation hp).2.1))
    h.zero h.update p.τ le_rfl k
  exact b.2.2.2.2.trans (congrArg (fun z : Int => (z : Zq)) result)

end MldsaGkr.Bridge.Sets
