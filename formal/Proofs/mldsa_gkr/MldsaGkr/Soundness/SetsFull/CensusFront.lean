import MldsaGkr.Soundness.SetsFull.Census

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Proof.Sets (depth_le)
open MldsaGkr.Census (Weight Earns classWeight)
open Profiles (Exchange exchanges layout)
theorem exchange_inputs (p : Params) (hp : Wide p) {d : Nat} (ok : DepthOK (variant p hp) d) :
    ∀ e ∈ exchanges (variant p hp) d, 0 < e.inputs ∧ 0 < e.draws := by
  intro e he
  exact of_decide_eq_true (List.all_eq_true.mp
    (Profiles.exchange_facts _ ok.1 (depth_le ok)).1 e he)

alias product_len := Proof.Protocol.Indexed.product_len
alias row_len := Proof.Protocol.Indexed.row_len
alias linear_len := Proof.Protocol.Indexed.linear_len

end MldsaGkr.Soundness.SetsFull
