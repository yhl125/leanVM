import InnerProver.Pack.Select
import InnerProver.Pack.Hint

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open BallPrefix Gates
open MldsaGkr.Rows.Hints (eqc_bits)
open BallCells (selector)

def pair (bs : List Bool) := (bs[0]!,bs[1]!)

-- Evaluate the same selector as Bridge.BallCells.row_step, including unused rows.
theorem sparse (c u : Nat → Bool) (j k : Nat) (hj : j < 256) (hk : k < 256)
    (x y : Bool × Bool) (xv : (c 9,c 10) = x) (yv : (c 11,c 12) = y)
    (sel : j = k → x = y) (a : wires c 0 8 = bits j 8) (b : wires u 0 8 = bits k 8) :
    Zeroes (SparseBall c u) ∧
    pair (port "nxt" (SparseBall c u).eval.2) =
      if j = k then (!(c 8),c 8) else if u 8 then x else y := by
  have e : (eqc (wires c 0 8) (wires u 0 8)).eval = decide (j = k) := by
    rw [a,b,eqc_bits _ _ hj hk]
  let pick (e x y : Bool) := x ^^^ (e &&& (x ^^^ y))
  let mid (i : Nat) := pick (u 8) (c (11+i)) (c (9+i))
  simp only [Zeroes,SparseBall,Program.eval_allocate,sb,Program.eval_bind,Program.eval_pure,e,eval_and]
  constructor
  · change ∀ v ∈ [decide (j = k) &&& (c 11 ^^^ c 9),decide (j = k) &&& (c 12 ^^^ c 10)], v = false
    by_cases eq : j = k
    · have same := (xv.trans (sel eq)).trans yv.symm
      obtain ⟨p,q⟩ := Prod.mk.inj same
      rw [p,q]
      cases c 11 <;> cases c 12 <;> simp [eq] <;> decide
    · simp [eq]; exact ⟨rfl,rfl⟩
  · change (pick (decide (j = k)) (mid 0) (~~~c 8),pick (decide (j = k)) (mid 1) (c 8)) = _
    rw [← xv,← yv]
    simp only [mid,pick,selector]
    by_cases eq : j = k <;> cases u 8 <;> simp [eq] <;> rfl

variable {x : Signed} {p : Position} {d : Decoded} {w : Words}

theorem sb_eval (h : RecordValues x w p d) (t k : Nat) (hk : k < 256) :
    let a := circuit x p d .sb (256*t+k)
    Zeroes a ∧
    pair (port "nxt" a.eval.2) =
      if rank p t = k then (!((sign p t).testBit 0),(sign p t).testBit 0)
      else if t < 39 ∧ 217+t = k then Values.cell (coeff p t (rank p t))
      else Values.cell (coeff p t k) := by
  obtain ⟨j,s,cj,ck⟩ := sb_fields h t k hk
  let u := publicBit .sb (256*t+k)
  have kb : wires u 0 8 = bits k 8 := by
    apply List.map_congr_left
    intro b hb
    simp [u,publicBit,List.mem_range.mp hb,show (256*t+k)%256 = k by omega]
  have z := sparse _ u _ k (rank_lt h t) hk _ _ cj ck (by intro e; rw [e]) j kb
  have pub : u 8 = decide (t < 39 ∧ 217+t = k) := by
    simp [u,publicBit,show (256*t+k)%256 = k by omega,show (256*t+k)/256 = t by omega]
  rw [s,pub] at z
  simp only [decide_eq_true_eq] at z
  exact z

theorem sb_next (h : RecordValues x w p d) (t : Fin 39) (k : Fin 256) :
    pair (port "nxt" (circuit x p d .sb (256*t.val+k.val)).eval.2) =
      Values.cell (coeff p (t.val+1) k.val) := by
  obtain ⟨_,_,_,_,_,eq⟩ := history_step h.ball.saved t
  have now : min 39 t.val = t.val := by omega
  have after : min 39 (t.val+1) = t.val+1 := by omega
  rw [(sb_eval h t k k.isLt).2,rank_eq h t t.isLt,coeff,coeff,coeff,now,after,eq,
    getElem!_pos (signedSwap _ _ _ _) k.val (show k.val < MLDSA.Spec.n from k.isLt),signedSwap_cell _ _ _ _ k]
  by_cases hit : p.ranks[t.val]! = k.val
  · rw [ite_eq_left hit,ite_eq_left hit,h.ball.sign t]
    have s : (sign p t).testBit 0 = decide ((p.ball[t.val/8]!.toNat >>> (t.val%8))%2 = 1) := by
      rw [sign,ite_eq_left t.isLt,Nat.testBit_zero,Nat.mod_mod]
    rw [s]
    split <;> simp_all only [decide_true,decide_false] <;> rfl
  · simp [hit,t.isLt,getElem!_pos (p.cells[t.val]!) k.val (show k.val < MLDSA.Spec.n from k.isLt),apply_ite Values.cell]

theorem sb_init (h : RecordValues x w p d) (k : Fin 256) :
    Values.cell (coeff p 0 k.val) = (false,false) := by
  obtain ⟨st,e,cs,_⟩ := h.ball.saved.2.2 0 (by decide)
  rw [trail,traceAt_zero] at e
  cases e
  change p.cells[0]! = Vector.replicate _ 0 at cs
  simp [coeff,cs,getElem!_pos (Vector.replicate MLDSA.Spec.n (0:ℤ)) k.val (show k.val < MLDSA.Spec.n from k.isLt),Values.cell]

theorem rows (h : RecordValues x w p d) : GoodRows x p d := by
  intro t r hr
  cases t with
  | rd =>
    obtain ⟨i,f,rfl⟩ := cut r hr
    exact (rd_eval h i f).1
  | zd => exact zd_eval h r hr
  | xa => exact xa_eval _
  | sc => exact sc_eval _
  | he => exact he_eval h r
  | hd => exact hd_eval h ⟨r,hr⟩
  | sb =>
    have e := (sb_eval h (r/256) (r%256) (by omega)).1
    rwa [show 256*(r/256)+r%256 = r by omega] at e
  | sj | ah => exact fun _ h => (List.not_mem_nil h).elim

end MldsaGkr.Prover.Pack
