import MldsaGkr.Extraction.SetsBase.Scheduled.Cut

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Profiles (suffixSchedule)
open LeanVM.Protocol.EndToEnd.Sound

variable (p : Params) (hp : Wide p) {d : Nat}

theorem stock_ladder (lo : 4 ≤ d) (hi : d ≤ 13) :
    LeanVM.Parameters.Whir.ladder (17+d) 1 = some (config (suffixSchedule (variant p hp) d)) := by
  have h := (Profiles.stock (variant p hp) lo (by omega)).1
  rw [ite_eq_left hi] at h
  exact h

theorem front_eq (lo : 4 ≤ d) (hi : d ≤ 13) : skFront p hp d = SetsBase.skFront p hp d := by
  delta skFront SetsBase.skFront skCommitStack WhirExt.skCommitStackS
  rw [stock_ladder p hp lo hi, show 16+(d+1) = 17+d by omega]
  cases config (suffixSchedule (variant p hp) d) <;> rfl

theorem skeleton_eq (lo : 4 ≤ d) (hi : d ≤ 13) : skInner p hp d = SetsBase.skInner p hp d := by
  delta skInner SetsBase.skInner skWhir WhirExt.skWhirS
  rw [front_eq p hp lo hi, stock_ladder p hp lo hi, show 16+(d+1) = 17+d by omega]

end MldsaGkr.Extraction.SetsBase.Scheduled
