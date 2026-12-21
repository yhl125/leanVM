import MldsaGkr.Soundness.SetsFull.CensusGadget

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Proof.Sets (depth_le)
open MldsaGkr.Census (Weight Earns classWeight)
open Profiles (Exchange exchanges layout)
theorem prefix_bill (p : Params) (hp : Wide p) {d : Nat}
    (ok : DepthOK (variant p hp) d) (b : Nat) (w : Weight) :
    Earns w (Profiles.prefixOpsFor (variant p hp) d ++ [.draw])
      (Profiles.fees (variant p hp) d b)
      (classWeight w (Profiles.front (variant p hp) d) + w 0 (Profiles.lead d b) + w 0 (6*b)) :=
  Profiles.front_bill _ ok.1 (depth_le ok) b w

end MldsaGkr.Soundness.SetsFull
