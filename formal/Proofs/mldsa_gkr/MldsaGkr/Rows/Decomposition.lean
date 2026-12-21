import MldsaGkr.Rows.Parametric

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec MLDSA.Lemmas.Parametric Gates

variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def digit (t : List B) (pos0 h : B) : Program B (List B) := do
  let hi := t.take 4
  let pos ← andBit pos0 (~~~t[4]!)
  let (up, _) ← add 4 hi (constant 1 4) default
  let (down, _) ← sub 4 hi (constant 1 4)
  mux h (← mux pos up down) hi

def roundWords (r : List B) (h : B) (t v : List B) : Program B (Outputs B) := do
  let (_, geQ) ← sub 24 (r ++ [default]) (constant 8380417 24)
  let (lhs, lc) ← add 23 r (constant 261887 23) default
  let (acc, _) ← sub 24 (List.replicate 19 default ++ t) (List.replicate 9 default ++ t)
  let (rhs, _) ← add 24 acc v default
  let (_, geV) ← sub 19 v (constant 523776 19)
  let (_, pos0) ← sub 19 v (constant 261888 19)
  let d ← digit t pos0 h
  return (geQ :: ((lhs ++ [lc]).zipWith (· ^^^ ·) rhs ++ [geV]),
    [("r",r), ("h",[h]), ("t",t), ("v",v), ("digit",d)])

def rounding (col : Nat → B) : Circuit B :=
  (roundWords (wires col 0 23) (col 23) (wires col 24 5) (wires col 29 19)).allocate
    0x3b3bbff803fe007fff007ffe007ffffefffffe

theorem digit_eval : ∀ (t : Fin 17) (pos h : Bool),
    (value (digit (bits t.val 5) pos h).eval : Int) =
      let hi : Int := if t.val = 16 then 0 else t.val
      if h then (if pos && (t.val != 16) then hi+1 else hi-1) % 16 else hi := by
  decide +kernel

theorem round_field (r t v : Nat) (h : Bool) (d : Int) (mask : Nat)
    (hr : r < 8388608) (ht : t < 32) (hv : v < 524288) :
    (∃ aux, Circuit.accepts ((roundWords (bits r 23) h (bits t 5) (bits v 19)).allocate mask) aux
      fun ps => d = (value (port "digit" ps) : Int)) ↔
    r < 8380417 ∧ r+261887 = 523776*t+v ∧ v < 523776 ∧
      d = (value (digit (bits t 5) (decide (261888 ≤ v)) h).eval : Int) := by
  rw [Program.exists_accepts]
  have hd : (default : Bool) = false := rfl
  simp only [Program.eval_allocate, roundWords, Program.eval_bind, Program.eval_pure, constant_bits, hd]
  simp (disch := simp) only [eval_add, eval_sub, value_append, value_bits, value_zeros,
    List.length_replicate, bits_length, Nat.add_zero, Bool.toNat_false]
  have ds (a b c e f : List Bool) :
      port "digit" [("r",a),("h",b),("t",c),("v",e),("digit",f)] = f := rfl
  simp only [ds, List.mem_cons, List.mem_append, or_imp, forall_and,
    List.not_mem_nil, false_implies, and_true]
  rw [all_xor_zero _ _ (by simp)]
  norm_num [value_append, value, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hv]
  by_cases carry : 8126721 ≤ r <;> simp only [carry, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

theorem digit_hint (p : Params) (hp : Wide p) (r : Zq) (h : Bool) (t v : Nat)
    (he : r.val+261887 = 523776*t+v) (hv : v < 523776) :
    (value (digit (bits t 5) (decide (261888 ≤ v)) h).eval : Int) = p.UseHint h r := by
  let : NeZero q := ⟨by decide⟩
  have hr : r.val < 8380417 := ZMod.val_lt r
  have ht : t < 17 := by omega
  have sz : p.γ₂ = 261888 ∧ p.m = 16 := by rcases hp with rfl | rfl <;> exact ⟨rfl,rfl⟩
  let hi : Int := if t = 16 then 0 else t
  let lo : Int := if t = 16 then (r.val : Int)-8380417 else (v : Int)-261887
  have hc : constraintsFor p r (hi,lo) := by
    unfold constraintsFor
    dsimp only [hi, lo]
    generalize r.val = x at *
    norm_num [q, sz.1, sz.2]
    split_ifs <;> omega
  have eq := (decompose_unique p (admissible hp) r).unique hc (decompose_constraints p (admissible hp) r)
  rw [digit_eval ⟨t, ht⟩ (decide (261888 ≤ v)) h, Params.UseHint, ← eq, sz.2]
  simp only [hi, lo, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  split_ifs <;> omega

theorem rounding_iff (p : Params) (hp : Wide p) (col : Nat → Bool) (d : Int) :
    (∃ aux, (rounding col).accepts aux fun ps => d = (value (port "digit" ps) : Int)) ↔
      let r := word col 0 23
      let t := word col 24 5
      let v := word col 29 19
      r < q ∧ r+261887 = 523776*t+v ∧ v < 523776 ∧ t ≤ 16 ∧
      d = p.UseHint (col 23) (r : Zq) ∧ 0 ≤ d ∧ d < 16 := by
  unfold rounding
  rw [word_bits, word_bits, word_bits, round_field _ _ _ _ _ _ (word_lt ..) (word_lt ..) (word_lt ..)]
  generalize word col 0 23 = r
  generalize word col 24 5 = t
  generalize word col 29 19 = v
  dsimp only
  refine and_congr_right fun hr => and_congr_right fun he => and_congr_right fun hv => ?_
  have er : (r : Zq).val = r := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (show r < q from hr)]
  rw [digit_hint p hp (r : Zq) (col 23) t v (by rw [er]; exact he) hv]
  have hh := useHint_range p (admissible hp) (col 23) (r : Zq)
  rw [show p.m = 16 by rcases hp with rfl | rfl <;> rfl] at hh
  omega

theorem rounding65 : type_of% (rounding_iff p65 wide65) := rounding_iff p65 wide65
theorem rounding87 : type_of% (rounding_iff p87 wide87) := rounding_iff p87 wide87

end MldsaGkr.Rows.Parametric
