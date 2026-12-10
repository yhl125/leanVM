import MldsaGkr.Soundness.Queries
import MldsaGkr.WhirExt.Opening

namespace MldsaGkr.WhirExt

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open MldsaGkr.Verifier
open LeanVM.Protocol.EndToEnd.Sound (levelsBits)

variable {p : ℕ}

def openingOpsS (s : Schedule p) := [.draw] ++ whirOps (16+p) 0 (config s)

def programOpsS (s : Schedule p) := prefixOps p ++ openingOpsS s

private theorem fits_of_unit {α : Type} (q : VerifierProgram α) (ops : List Verifier.Op)
    (hf : Fits (fun _ ↦ True) ops (q.bind fun _ ↦ .ret ())) : Fits (fun _ ↦ True) ops q := by
  induction q generalizing ops with
  | ret => cases hf; exact .ret trivial
  | fail => exact .fail
  | read k ih => cases hf with | read hk => exact .read fun x ↦ ih x _ (hk x)
  | sample k ih => cases hf with | draw hk => exact .draw fun x ↦ ih x _ (hk x)
  | grind b k ih => cases hf with | work hk => exact .work (ih _ hk)
  | commit h w r k ih => cases hf with | commit hk => exact .commit (ih _ hk)
  | query i ps k ih => cases hf with | query hk => exact .query fun x ↦ ih x _ (hk x)

theorem openingFitS (s : Schedule p) (cs : List StackClaim) :
    Fits (fun _ ↦ True) (openingOpsS s) (openingG s cs) := by
  apply fits_of_unit
  rw [opening_unit]
  exact (Fits.check _).seq fun _ _ ↦ Fits.sample.seq fun _ _ ↦
    whirFit (16+p) _ _ (config s) 0 ⟨_, [], []⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem levelsBits_ge (lo : 4 ≤ p) (hi : p ≤ 24) :
    122 ≤ levelsBits (config (generated p)) := by interval_cases p <;> decide +kernel

theorem levels_count (lo : 4 ≤ p) (hi : p ≤ 24) :
    (config (generated p)).length = 1 + (p + 5 + 3) / 4 := by interval_cases p <;> decide +kernel

theorem QV_add_le_B (lo : 4 ≤ p) (hi : p ≤ 24) :
    QV (generated p) + 90 ≤ 2 ^ max 15 (p+2) := by interval_cases p <;> decide +kernel

def shortWidth : Verifier.Op → Bool
  | .commit _ w => decide (w ≤ 64)
  | _ => true

theorem widthsLE (lo : 4 ≤ p) (hi : p ≤ 24) : (programOpsS (generated p)).all shortWidth = true := by
  have red := reductions_all p (hi.trans (by decide)) shortWidth rfl rfl (fun _ _ ↦ rfl)
  simp only [programOpsS, prefixOps, List.all_append, red, Bool.and_true]
  change (openingOpsS (generated p)).all shortWidth = true
  interval_cases p <;> decide +kernel

end MldsaGkr.WhirExt
