import MldsaGkr.Soundness.SetsFull.CensusOpening
import MldsaGkr.Soundness.SetsFull.CensusPrices

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Proof.Sets (depth_le)
open MldsaGkr.Census (Weight Earns classWeight)
open Profiles (Exchange exchanges layout)
theorem levels_weight (p : Params) (hp : Wide p) {d : Nat} (ok : DepthOK (variant p hp) d)
    (w : Weight) (b : Nat) :
    let s := Profiles.schedule (variant p hp) d
    let l := max b s.ℓ₀
    ((Profiles.eventsFor (variant p hp) d b).map (fun r => w r.work r.numerator)).sum =
      classWeight w (Profiles.front (variant p hp) d) + w 0 (Profiles.lead d l) +
        w 0 (6*l) + classWeight w (levelPrices s.levels) :=
  charge_scan p hp ok w _ _ _ _ (prefix_bill p hp ok _ w) (Profiles.no_query _ _)

end MldsaGkr.Soundness.SetsFull
