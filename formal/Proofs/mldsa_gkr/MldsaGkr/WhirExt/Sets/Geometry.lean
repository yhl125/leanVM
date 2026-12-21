import MldsaGkr.WhirExt.Geometry
import MldsaGkr.WhirExt.Sets.Opening
import MldsaGkr.Soundness.SetsRom.Queries

namespace MldsaGkr.WhirExt.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (DepthOK)
open Profiles (schedule suffixSchedule)
open LeanVM.Protocol.Verifier
open MldsaGkr.Verifier (Fits)

variable (p : Params) (hp : Wide p) {d : Nat}

theorem openingOps_eq (d : Nat) :
    Profiles.openingSteps (schedule (variant p hp) d) = openingOpsS (suffixSchedule (variant p hp) d) := by
  delta Profiles.openingSteps openingOpsS
  rw [show 17+d = 16+(d+1) by omega]
  rfl

theorem openingFitS (d : Nat) (cs : List StackClaim) :
    Fits (fun _ => True) (Profiles.openingSteps (schedule (variant p hp) d))
      (Soundness.SetsRom.openingG p hp d cs) := by
  rw [openingOps_eq, Soundness.SetsRom.opening_eq]
  exact WhirExt.openingFitS _ _

theorem levels_count (ok : DepthOK (variant p hp) d) :
    (config (schedule (variant p hp) d)).length = 1 + (d+6+3)/4 := by
  have eq := (Profiles.geometry (variant p hp) ok.1 (depth_le ok)).2.1
  rw [eq, show 17+d-11 = d+6 by omega]

theorem QV_add_le_B (ok : DepthOK (variant p hp) d) :
    Soundness.SetsRom.QV p hp d + 90 ≤ 2 ^ max 15 (d+2) :=
  (Profiles.query_bounds (variant p hp) ok.1 (depth_le ok)).2.2.2.2.2.2.1

theorem widthsLE (ok : DepthOK (variant p hp) d) :
    (Verifier.Sets.programOps (variant p hp) (schedule (variant p hp) d)).all shortWidth = true := by
  have red := Proof.Rom.Sets.reductions_all p hp ok shortWidth rfl rfl
  delta Verifier.Sets.programOps
  rw [← Verifier.Sets.prefix_eq _ ok, List.all_append, List.all_append, red, Bool.and_true,
    openingOps_eq]
  have hs : suffixSchedule (variant p hp) d = generated (d+1) :=
    congrArg Schedule.mk (Profiles.checked (variant p hp) ok.1 (depth_le ok)).2
  rw [hs]
  have hi := depth_le ok
  have hw := WhirExt.widthsLE (p := d+1) (by have := ok.1; omega) (by omega)
  change (prefixOps (d+1) ++ openingOpsS (generated (d+1))).all shortWidth = true at hw
  rw [List.all_append, Bool.and_eq_true] at hw
  change (openingOpsS (generated (d+1))).all shortWidth = true
  exact hw.2

end MldsaGkr.WhirExt.Sets
