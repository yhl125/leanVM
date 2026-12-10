import MldsaGkr.Rows.Arithmetic
import MldsaGkr.Rows.Templates
import MLDSA.Lemmas.Rounding

namespace MldsaGkr.Rows
open MLDSA.Spec MLDSA.Lemmas.Rounding Gates

def rdColumns (r : Nat) (h : Bool) (t v i : Nat) : Bool :=
  if i < 23 then r.testBit i else if i = 23 then h
  else if i < 30 then t.testBit (i-24) else v.testBit (i-30)

/-- Only t, v and the committed AND outputs are chosen by the witness. -/
def RDRow (r : Zq) (h : Bool) (w₁ : Int) : Prop :=
  ∃ (t : Fin 64) (v : Fin 262144) (aux : List Bool), (Rounding (rdColumns r.val h t v)).accepts aux fun ps =>
    w₁ = (value (port "digit" ps) : Int)

private theorem rd_parts (r : Nat) (h : Bool) (t v : Nat) :
    rd (rdColumns r h t v) = rdWords (bits r 23) h (bits t 6) (bits v 18) := by rfl

private theorem scaled_eval (t : Nat) (ht : t < 64) :
    (scaledT (bits t 6)).eval = bits (190464*t) 24 := by
  have hdef : (default : Bool) = false := rfl
  simp (disch := simp) only [scaledT, List.foldlM_cons, List.foldlM_nil,
    hdef, Program.eval_bind, Program.eval_pure, eval_add, value_append, value_bits,
    List.length_append, List.length_replicate, bits_length, value_zeros, Bool.toNat_false,
    Nat.mul_zero, Nat.zero_add, Nat.add_zero]
  congr 1
  norm_num1
  simp (disch := lia) only [Nat.mod_eq_of_lt]
  lia

private theorem all_xor_zero (xs ys : List Bool) (h : xs.length = ys.length) :
    (∀ b ∈ xs.zipWith (· ^^^ ·) ys, b = false) ↔ value xs = value ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp, ih _ h, value]
      cases a <;> cases b <;> simp +decide <;> lia

/-- The 6-bit selector is small enough to check exhaustively in the kernel.
    The division and scale bounds below establish the domain t ≤ 44. -/
private theorem digit_eval : ∀ (t : Fin 45) (p h : Bool),
    (value (rdDigit (bits t.val 6) p h).eval : Int) =
      let hi : Int := if t.val = 44 then 0 else t.val
      if h then (if p && (t.val != 44) then hi+1 else hi-1) % 44 else hi := by
  decide +kernel

theorem rd_field (r t v : Nat) (h : Bool) (w₁ : Int)
    (hr : r < 8388608) (ht : t < 64) (hv : v < 262144) :
    (∃ aux, (Rounding (rdColumns r h t v)).accepts aux fun ps => w₁ = (value (port "digit" ps) : Int)) ↔
    r < 8380417 ∧ r+95231 = 190464*t+v ∧ v < 190464 ∧
      w₁ = (value (rdDigit (bits t 6) (decide (95232 ≤ v)) h).eval : Int) := by
  rw [Program.exists_accepts]
  have hd : (default : Bool) = false := rfl
  simp only [Rounding, Program.eval_allocate, rd_parts, rdWords, Program.eval_bind, Program.eval_pure,
    constant_bits, scaled_eval _ ht, hd]
  simp (disch := simp) only [eval_add, eval_sub, value_append, value_bits, value_zeros,
    bits_length, Nat.mul_zero, Nat.add_zero, Bool.toNat_false]
  have digitPort (a b c d e : List Bool) :
      port "digit" [("r",a),("h",b),("t",c),("v",d),("digit",e)] = e := rfl
  simp only [digitPort, List.mem_cons, List.mem_append, or_imp, forall_and,
    List.not_mem_nil, false_implies, and_true]
  rw [all_xor_zero _ _ (by simp)]
  norm_num [value_append, value, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hv]
  by_cases c : 8293377 ≤ r <;> simp only [c, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> lia

private theorem digit_useHint (r : Zq) (h : Bool) (t v : Nat)
    (he : r.val+95231 = 190464*t+v) (hv : v < 190464) :
    (value (rdDigit (bits t 6) (decide (95232 ≤ v)) h).eval : Int) = UseHint h r := by
  let : NeZero q := ⟨by decide⟩
  have hr : r.val < 8380417 := ZMod.val_lt r
  have ht : t < 45 := by lia
  let hi : Int := if t = 44 then 0 else t
  let lo : Int := if t = 44 then (r.val : Int)-8380417 else (v : Int)-95231
  have hc : Constraints r (hi,lo) := by
    unfold Constraints
    dsimp only [hi, lo]
    generalize r.val = x at *
    norm_num [q, m, γ₂]
    split_ifs <;> lia
  have hp := (decompose_unique r).unique hc (decompose_constraints r)
  rw [digit_eval ⟨t, ht⟩ (decide (95232 ≤ v)) h, UseHint, ← hp]
  dsimp only
  dsimp only [hi, lo]
  rw [show m = 44 from by decide]
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  split_ifs <;> lia

/-- Every canonical residue and both hint bits, including the q−1 corner. -/
theorem rd_iff (w' : Zq) (h : Bool) (w₁ : Int) :
    RDRow w' h w₁ ↔ w₁ = UseHint h w' := by
  let : NeZero q := ⟨by decide⟩
  have hr : w'.val < 8380417 := ZMod.val_lt w'
  constructor
  · rintro ⟨t,v,aux,ha⟩
    obtain ⟨_, he,hv,hd⟩ := (rd_field _ _ _ h w₁ (by lia) t.isLt v.isLt).mp ⟨aux,ha⟩
    exact hd.trans (digit_useHint w' h t v he hv)
  · intro he
    let t := (w'.val+95231)/190464
    let v := (w'.val+95231)%190464
    have ht : t < 64 := by dsimp [t]; lia
    have hv : v < 190464 := Nat.mod_lt _ (by decide)
    have hd : w'.val+95231 = 190464*t+v := by dsimp [t,v]; lia
    refine ⟨⟨t,ht⟩, ⟨v,by lia⟩, ?_⟩
    apply (rd_field w'.val t v h w₁ (by lia) ht (by lia)).2
    exact ⟨hr, hd, hv, he.trans (digit_useHint w' h t v hd hv).symm⟩

end MldsaGkr.Rows
