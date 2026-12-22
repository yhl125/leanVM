import InnerProver.Pack.Slices

namespace MldsaGkr.Prover.Pack
open Values hiding cell
open Inputs Bridge Bridge.ConstraintWiring MldsaGkr.Rows

def rank (p : Position) (t : Nat) := p.ranks.getD t 0
def sign (p : Position) (t : Nat) := if t < 39 then (p.ball[t/8]!.toNat >>> (t%8))%2 else 0
def coeff (p : Position) (t k : Nat) := (p.cells[min 39 t]!)[k]!

theorem code (a : ℤ) :
    cell a < 4 ∧ (cell a).testBit 0 = (Values.cell a).1 ∧
    (cell a).testBit 1 = (Values.cell a).2 := by
  unfold cell Values.cell
  by_cases p : a = 1
  · subst a; decide
  by_cases n : a = -1
  · subst a; decide
  simp [p,n]

theorem sign_lt (p : Position) (t : Nat) : sign p t < 2 := by
  unfold sign; split <;> omega

theorem sign_bit (p : Position) (t : Nat) (ht : t < 39) :
    (sign p t).testBit 0 = p.ball[t/8]!.toNat.testBit (t%8) := by
  rw [sign,ite_eq_left ht,Nat.testBit_zero,Nat.mod_mod]; simp [Nat.testBit]

variable {x : Signed} {p : Position} {d : Decoded} {w : Words}

theorem rank_eq (h : RecordValues x w p d) (t : Nat) (ht : t < 39) :
    rank p t = p.ranks[t]! := by
  have l : t < p.ranks.size := by rw [h.ball.saved.1]; exact ht
  simp [rank,Array.getD,l,getElem!_pos]

theorem rank_lt (h : RecordValues x w p d) (t : Nat) : rank p t < 256 := by
  by_cases ht : t < 39
  · obtain ⟨_,_,_,_,le,_⟩ := history_step h.ball.saved ⟨t,ht⟩
    rw [rank_eq h t ht]
    simp only at le
    omega
  · have l : ¬t < p.ranks.size := by rw [h.ball.saved.1]; exact ht
    simp [rank,Array.getD,l]

theorem selection_bits (h : RecordValues x w p d) (t : Nat) :
    selection p t < 2^11 ∧
    ∀ b, (selection p t).testBit b =
      if b < 8 then (rank p t).testBit b else if b < 9 then (sign p t).testBit (b-8)
      else (cell (coeff p t (rank p t))).testBit (b-9) := by
  let j := rank p t
  let y := cell (coeff p t j)
  have a : j < 2^8 := rank_lt h t
  have b := sign_lt p t
  have c : y < 4 := (code _).1
  have lo : j + (sign p t <<< 8) < 2^9 := by rw [Nat.shiftLeft_eq]; omega
  change j + (sign p t <<< 8) + (y <<< 9) < 2^11 ∧ _
  refine ⟨by rw [Nat.shiftLeft_eq y]; omega,?_⟩
  intro i
  change (j + (sign p t <<< 8) + (y <<< 9)).testBit i = _
  rw [split_bit _ _ lo,split_bit _ _ a]
  split_ifs <;> first | omega | rfl

theorem sb_bit (h : RecordValues x w p d) (r b : Nat) :
    (valueAt x p d .sb r).testBit b = if b < 11 then (selection p (r/256)).testBit b else
      (cell (coeff p (r/256) (r%256))).testBit (b-11) :=
  split_bit _ _ (selection_bits h _).1

theorem sb_fields (h : RecordValues x w p d) (t k : Nat) (hk : k < 256) :
    let c := (valueAt x p d .sb (256*t+k)).testBit
    wires c 0 8 = bits (rank p t) 8 ∧ c 8 = (sign p t).testBit 0 ∧
    (c 9,c 10) = Values.cell (coeff p t (rank p t)) ∧
    (c 11,c 12) = Values.cell (coeff p t k) := by
  intro c
  have e (i : Nat) : c i = if i < 11 then (selection p t).testBit i else
      (cell (coeff p t k)).testBit (i-11) := by
    unfold c; rw [sb_bit h,show (256*t+k)/256 = t by omega,show (256*t+k)%256 = k by omega]
  refine ⟨?_,?_,?_,?_⟩
  · apply List.map_congr_left
    intro b hb
    have lt := List.mem_range.mp hb
    rw [Nat.zero_add,e,ite_eq_left (by omega),(selection_bits h t).2,ite_eq_left lt]
  · rw [e,ite_eq_left (by decide),(selection_bits h t).2,ite_eq_right (by decide),ite_eq_left (by decide)]
  · rw [e,e,ite_eq_left (by decide),ite_eq_left (by decide),
      (selection_bits h t).2,(selection_bits h t).2]
    exact Prod.ext (code _).2.1 (code _).2.2
  · rw [e,e]; exact Prod.ext (code _).2.1 (code _).2.2

end MldsaGkr.Prover.Pack
