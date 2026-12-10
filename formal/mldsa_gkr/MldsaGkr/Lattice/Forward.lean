module

public import MldsaGkr.Lattice.Schedule
import Mathlib.Tactic.LinearCombination

@[expose] public section
namespace MldsaGkr.Lattice
open MLDSA.Spec Finset Schedule

abbrev Trace := Fin 9 → Fin 256 → ℤ
abbrev Aux := Fin 8 → Fin 128 → ℤ

/-- Both integer residuals, at the two committed addresses of every row. -/
def Residuals (W : Trace) (k' ep em : Aux) : Prop :=
  ∀ (h : Fin 8) (j : Fin 128),
    let a := W h.castSucc (address h j false)
    let b := W h.castSucc (address h j true)
    let a' := W h.succ (address h j false)
    let b' := W h.succ (address h j true)
    twiddle h j * b + a - a' - k' h j * q = 0 ∧
      2 * a - a' - b' - ep h j * q + em h j * q = 0

private theorem butterfly {W : Trace} {k' ep em : Aux} (rows : Residuals W k' ep em)
    (h : Fin 8) (j : Fin 128) (s : Bool) :
    (W h.succ (address h j s) : Zq) =
      (W h.castSucc (address h j false) : Zq) +
      (if s then -(twiddle h j : Zq) else (twiddle h j : Zq)) *
        (W h.castSucc (address h j true) : Zq) := by
  obtain ⟨m, t⟩ := rows h j
  replace m := congrArg (fun x : ℤ => (x : Zq)) m
  replace t := congrArg (fun x : ℤ => (x : Zq)) t
  push_cast at m t
  simp only [ZMod.natCast_self, mul_zero, sub_zero, add_zero] at m t
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · linear_combination -m
  · linear_combination m - t

private def word (W : Trace) (s : Fin 9) (i : Nat) : Zq :=
  (W s (Fin.ofNat 256 i) : Zq)

-- Evaluate the contiguous block containing f, with its first word at exponent zero.
private def blockValue (W : Trace) (s : Fin 9) (f : Fin 256) : Zq :=
  ∑ i ∈ range (width s), word W s (start s f + i) * root f ^ i

private theorem row_in_block {W : Trace} {k' ep em : Aux} (rows : Residuals W k' ep em)
    (h : Fin 8) (f : Fin 256) (i : Nat) (hi : i < half h) :
    word W h.succ (start h.succ f + i) =
      word W h.castSucc (start h.castSucc f + i) +
      root f ^ half h * word W h.castSucc (start h.castSucc f + (half h + i)) := by
  obtain ⟨bound, base, child⟩ := group_bounds h f
  let j : Fin 128 := ⟨groupIdx h f * half h + i, by lia⟩
  have div : j.val / half h = groupIdx h f := by
    simp [j, Nat.add_comm _ i, Nat.add_mul_div_right _ _ (by lia : 0 < half h),
      Nat.div_eq_of_lt hi]
  have rem : j.val % half h = i := by simp [j, Nat.mod_eq_of_lt hi]
  have addr (s : Bool) : Fin.ofNat 256
      (start h.castSucc f + (if s then half h else 0) + i) = address h j s := by
    apply Fin.ext
    simp only [Fin.ofNat, address, base, div, rem]
    exact Nat.mod_eq_of_lt (by simpa [address, div, rem] using (address h j s).isLt)
  have step := butterfly rows h j (upper h f)
  rw [slot_eq, div, ← frequency_half] at step
  simp only [word, child, ← addr, Bool.false_eq_true, ↓reduceIte, add_zero,
    Nat.add_assoc] at step ⊢
  exact step

private theorem preserve {W : Trace} {k' ep em : Aux} (rows : Residuals W k' ep em)
    (h : Fin 8) (f : Fin 256) : blockValue W h.succ f = blockValue W h.castSucc f := by
  have widths : width h.succ = half h ∧ width h.castSucc = half h + half h := by
    revert h; decide +kernel
  unfold blockValue
  rw [widths.1, widths.2, sum_range_add, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [row_in_block rows h f i (mem_range.mp hi), pow_add]
  ring

/-- Every integral solution of the eight committed stages evaluates its input at all FIPS roots. -/
theorem forward_network (W : Trace) (k' ep em : Aux) (rows : Residuals W k' ep em)
    (f : Fin 256) : (W 8 f : Zq) = evalAt (fun t => (W 0 t : Zq)) f := by
  have stages (s : Fin 9) : blockValue W s f = blockValue W 0 f := by
    induction s using Fin.induction with
    | zero => rfl
    | succ h ih => exact (preserve rows h f).trans ih
  have last : blockValue W 8 f = (W 8 f : Zq) := by
    simp [blockValue, width, start, word, Fin.ofNat, Nat.mod_eq_of_lt f.isLt]
  have first : blockValue W 0 f = evalAt (fun t => (W 0 t : Zq)) f := by
    rw [blockValue, evalAt, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    change Fin 256 at i
    simp [width, start, word, Fin.ofNat, Nat.div_eq_of_lt f.isLt, Nat.mod_eq_of_lt i.isLt]
  exact last.symm.trans ((stages 8).trans first)

end MldsaGkr.Lattice
