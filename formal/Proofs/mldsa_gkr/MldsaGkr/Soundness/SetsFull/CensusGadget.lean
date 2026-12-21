import MldsaGkr.Soundness.SetsFull.CensusFront

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Proof.Sets (depth_le)
open MldsaGkr.Census (Weight Earns classWeight)
open Profiles (Exchange exchanges layout)
alias keccak_len := Proof.Protocol.Indexed.keccak_len
alias family_len := Proof.Protocol.Indexed.family_len

/-- The stream includes all gadget layers and the two shared mixes. -/
theorem exchanges_bill (p : Params) (hp : Wide p) {d : Nat}
    (ok : DepthOK (variant p hp) d) (w : Weight) :
    let es := exchanges (variant p hp) d
    Earns w (es.flatMap Exchange.ops) (es.flatMap Exchange.fees)
      (classWeight w (Profiles.front (variant p hp) d)) := by
  rw [← Profiles.exchange_total _ ok.1 (depth_le ok)]
  exact exchange_bill _ _ (exchange_inputs p hp ok)

end MldsaGkr.Soundness.SetsFull
