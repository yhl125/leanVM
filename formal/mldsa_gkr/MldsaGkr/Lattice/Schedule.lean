module

public import MldsaGkr.Lattice.Network
import Mathlib.Tactic.FinCases

@[expose] public section
namespace MldsaGkr.Lattice.Schedule
open MLDSA.Spec

def width (s : Fin 9) := 2 ^ (8 - s.val)
def start (s : Fin 9) (f : Fin 256) := f.val / width s * width s
def groupIdx (h : Fin 8) (f : Fin 256) := f.val / (2 * half h)
def upper (h : Fin 8) (f : Fin 256) := (f.val / half h) % 2 == 1

def groupRoot (h : Fin 8) (g : Nat) : Zq :=
  (1753 : Zq) ^ BitRev8 (2 ^ h.val + g)

-- Check each public stage separately to bound the memory used by kernel reduction.
set_option Elab.async false
set_option maxHeartbeats 600000 in
set_option maxRecDepth 10000 in
theorem slot_eq (h : Fin 8) (j : Fin 128) :
    (twiddle h j : Zq) = groupRoot h (j.val / half h) := by
  revert j
  fin_cases h <;> as_aux_lemma => decide +kernel

set_option maxRecDepth 10000 in
theorem frequency_half (h : Fin 8) (f : Fin 256) :
    root f ^ half h =
      if upper h f then -groupRoot h (groupIdx h f) else groupRoot h (groupIdx h f) := by
  revert f
  fin_cases h <;> as_aux_lemma => decide +kernel

theorem group_bounds (h : Fin 8) (f : Fin 256) :
    groupIdx h f * half h + half h ≤ 128 ∧
    start h.castSucc f = 2 * half h * groupIdx h f ∧
    start h.succ f = start h.castSucc f + (if upper h f then half h else 0) := by
  revert f
  fin_cases h <;> as_aux_lemma => decide +kernel

end MldsaGkr.Lattice.Schedule
