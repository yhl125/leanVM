import InnerProver.Pack.Layout

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open MLDSA.Spec MLDSA.Lemmas.ZEncoding

def tested (p : Position) (s u : Nat) :=
  if u < 336 then p.candidates[336*s+u]! else q

def trialByte (p : Position) (j : Nat) := (p.ball.getD (8+j) 255).toNat

theorem bits_get (x n i : Nat) (hi : i < n) : (bits x n)[i]! = x.testBit i := by
  simp [bits,getElem!_pos,hi]

theorem bit_of {c : Nat → Bool} {n x : Nat} (h : ∀ j < n, c j = x.testBit j) (hx : x < 2^n) :
    bitValue c n = x := (bitValue_congr n h).trans (bitValue_of_testBit x n hx)

variable {P : Nat} {g : Records.Stack P} {i : Fin P}
  {x : Signed} {p : Position} {d : Decoded} {w : Words}

theorem tested_lt (h : RecordValues x w p d) (s : Fin 16) (u : Nat) :
    tested p s u < 2^23 := by
  unfold tested
  split
  · next hu => rw [Nat.mul_comm 336]; exact (h.matrix.getC s ⟨u,hu⟩).2
  · decide

theorem xa_val (x : Signed) (p : Position) (d : Decoded) (s : Fin 16) (u : Nat) (hu : u < 512) :
    valueAt x p d .xa (512*s.val+u) =
      tested p s u + (xaCount (stream d.rho s) u <<< 23) := by
  have e : Fin.ofNat 16 s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have reset : (if u == 0 then 0 else xaCount (stream d.rho s) u) =
      xaCount (stream d.rho s) u := by
    split
    · next h => rw [beq_iff_eq.mp h]; rfl
    · rfl
  unfold valueAt row
  dsimp only [ord]
  rw [show (512*s.val+u)/512 = s.val by omega,show (512*s.val+u)%512 = u by omega,e,reset]
  rfl

theorem Layout.bit (h : Layout g i x p d) (t : Table) (r j : Nat)
    (hr : r < t.height) (hj : j < t.primary) :
    rowCol g i t r j = (valueAt x p d t r).testBit j :=
  (rowCol_eq g i t r j (by omega)).trans (h.primary t r j hr hj)

theorem Layout.xa_fields (h : Layout g i x p d) (s : Fin 16) (u : Nat) (hu : u < 512) :
    let r := 512*s.val+u
    let c := rowCol g i .xa r
    let a := xaCount (stream d.rho s) u
    MatrixRows.val c = tested p s u ∧ MatrixRows.ord c = a ∧
    c 55 = decide (tested p s u < q ∧ a < 256) ∧
    MatrixRows.out c "nxt" = bits (xaCount (stream d.rho s) (u+1)) 9 := by
  intro r c a
  obtain ⟨_,v⟩ := h.values
  have hr : r < Table.xa.height := by change 512*s.val+u < 8192; omega
  have lt := tested_lt v s u
  have e (j : Nat) (hj : j < 32) :
      c j = if j < 23 then (tested p s u).testBit j else a.testBit (j-23) := by
    rw [show c j = _ from h.bit .xa r j hr hj,xa_val x p d s u hu,split_bit _ _ lt]
  have val : MatrixRows.val c = tested p s u := bit_of
    (fun j hj => (e j (by omega)).trans (ite_eq_left hj)) lt
  have ar : MatrixRows.ord c = a := by
    apply bit_of _ (show a < 2^9 from xa_bound ..)
    intro j hj
    rw [e _ (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
  have ok := MatrixRows.xa_ports c (accepts_of_pointwise _ _ (h.row .xa r hr))
  rw [MatrixRows.em_column,val,ar,List.cons.injEq] at ok
  refine ⟨val,ar,ok.1.1,?_⟩
  rw [v.matrix.next]
  exact ok.2

theorem Layout.sc_fields (h : Layout g i x p d) (r : Nat) (hr : r < 512) :
    let c := rowCol g i .sc r
    let a := scCount p.ball r
    BallChoices.indexByte c = trialByte p r ∧ BallChoices.counter c = a ∧
    c 34 = BallChoices.eligible a (trialByte p r) ∧
    BallChoices.portSampleChallenge c "nxt" = bits (scCount p.ball (r+1)) 6 := by
  intro c a
  have lt : trialByte p r < 2^8 := UInt8.toNat_lt _
  have e (j : Nat) (hj : j < 14) :
      c j = if j < 8 then (trialByte p r).testBit j else a.testBit (j-8) :=
    (h.bit .sc r j hr hj).trans (split_bit a j lt)
  have val : BallChoices.indexByte c = trialByte p r := bit_of
    (fun j hj => (e j (by omega)).trans (ite_eq_left hj)) lt
  have ar : BallChoices.counter c = a := by
    have bd : a ≤ 39 := sc_bound _ _
    apply bit_of _ (show a < 2^6 by omega)
    intro j hj
    rw [e _ (by omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
  have ok := BallChoices.sc_ports c (accepts_of_pointwise _ _ (h.row .sc r hr))
    (by rw [ar]; exact sc_bound ..)
  rw [val,ar] at ok
  exact ⟨val,ar,ok.1,ok.2⟩

end MldsaGkr.Prover.Pack
