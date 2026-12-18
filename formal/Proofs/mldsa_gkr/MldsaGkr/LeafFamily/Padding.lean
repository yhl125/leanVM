import MldsaGkr.LeafFamily.Intervals
import MldsaGkr.Reduction.Sumcheck
import LeanVM.Parameters.Field

namespace MldsaGkr.LeafFamily

open LeanVM.Parameters LeanVM.Protocol.Verifier MldsaGkr.Reduction
open TerminalDraw (weight Bits)

def highBits (p w x : Nat) : Bits (p-w) := fun i => x.testBit (i.val+w)

/-- The coordinate at the low end of the product has index b.width. The
negative literal of weight is 1 + tp in the leaf's characteristic two. -/
noncomputable def blockSelector (p : Nat) (tp : Nat → E) (b : Block) : E :=
  weight (fun i : Fin (p-b.width) => tp (i.val+b.width)) (highBits p b.width b.base)

private theorem highBits_eq {p w a x : Nat} (ha : a < 2^p) (hx : x < 2^p) :
    highBits p w a = highBits p w x ↔ a / 2^w = x / 2^w := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_div_two_pow]
    by_cases hi : i < p-w
    · exact congrFun h ⟨i,hi⟩
    · have hp : 2^p ≤ 2^(i+w) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (ha.trans_le hp), Nat.testBit_lt_two_pow (hx.trans_le hp)]
  · intro h
    funext i
    exact (Nat.testBit_div_two_pow ..).symm.trans
      ((congrArg (fun t : Nat => t.testBit i.val) h).trans (Nat.testBit_div_two_pow ..))

def bitPoint (x i : Nat) : E := if x.testBit i then 1 else 0

theorem blockSelector_vertex {p x : Nat} {b : Block} (hx : x < 2^p)
    (hb : b.base < 2^p) (ha : 2^b.width ∣ b.base) :
    blockSelector p (bitPoint x) b = if b.base ≤ x ∧ x < b.stop then 1 else 0 := by
  classical
  change weight (Sumcheck.vertex (highBits p b.width x)) _ = _
  rw [Sumcheck.weight_vertex]
  congr 1
  apply propext
  rw [highBits_eq hb hx]
  obtain ⟨q,hq⟩ := ha
  have hp := Nat.two_pow_pos b.width
  simp only [Block.stop, hq, Nat.mul_div_cancel_left _ hp]
  rw [eq_comm, Nat.div_eq_iff hp, Nat.mul_comm q]
  omega

noncomputable def padSum (p lo hi : Nat) (tp : Nat → E) :=
  ((intervals lo hi).map (blockSelector p tp)).sum

private theorem sum_between (p lo hi x : Nat) (hh : hi ≤ 2^p) (hx : x < 2^p) :
    padSum p lo hi (bitPoint x) = if lo ≤ x ∧ x < hi then 1 else 0 := by
  unfold padSum
  rw [intervals]
  split
  · rename_i h
    let w := width lo hi
    have hs := fits h
    simp only [List.map_cons, List.sum_cons]
    rw [blockSelector_vertex hx (h.trans_le hh) (aligned lo hi)]
    change (if lo ≤ x ∧ x < lo+2^w then (1:E) else 0) +
      padSum p (lo+2^w) hi (bitPoint x) = _
    rw [sum_between p (lo+2^w) hi x hh hx]
    change lo+2^w ≤ hi at hs
    have hl := Nat.le_add_right lo (2^w)
    split_ifs <;> first | omega | simp
  · simp only [List.map_nil, List.sum_nil]
    rw [ite_eq_right (by omega)]
termination_by hi-lo
decreasing_by have := Nat.two_pow_pos (width lo hi); omega

/-- A p-bit word ranges over the entire Boolean cube. Bit i has weight 2^i. -/
theorem padding_indicator (p n : Nat) (_hn : n ≤ 2^p) (tp : BitVec p) :
    padSum p n (2^p) (bitPoint tp.toNat) = if n ≤ tp.toNat then 1 else 0 := by
  simpa [tp.isLt] using sum_between p n (2^p) tp.toNat le_rfl tp.isLt

/-- The last four bytes of the two domain tags are "af/r" and "af/p",
read little endian. The same index contribution occurs in either branch. -/
theorem tag_selects (p n : Nat) (hn : n ≤ 2^p) (tp : BitVec p) (idx : E) :
    let r := 0x722f6661
    let s := 0x702f6661
    eOfNat r + idx + eOfNat (r ^^^ s) * padSum p n (2^p) (bitPoint tp.toNat) =
      (if n ≤ tp.toNat then eOfNat s else eOfNat r) + idx := by
  dsimp only
  rw [padding_indicator p n hn tp]
  split_ifs
  · rw [mul_one, add_right_comm]
    rfl
  · simp

theorem tag_padding_iff (p n : Nat) (hn : n ≤ 2^p) (tp : BitVec p) (idx : E) :
    eOfNat 0x722f6661 + idx + eOfNat (0x722f6661 ^^^ 0x702f6661) *
        padSum p n (2^p) (bitPoint tp.toNat) = eOfNat 0x702f6661 + idx ↔ n ≤ tp.toNat := by
  rw [tag_selects p n hn tp idx, add_left_inj]
  have hne : eOfNat 0x722f6661 ≠ eOfNat 0x702f6661 := by decide
  split_ifs <;> simp_all

end MldsaGkr.LeafFamily
