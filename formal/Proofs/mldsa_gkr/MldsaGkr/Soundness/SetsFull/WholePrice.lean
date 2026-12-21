import MldsaGkr.Soundness.SetsFull.FrontBill

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Proof.Protocol
open LeanVM.Protocol.Compile

alias finish_price := Indexed.finish_price

theorem cert_charge (p : Params) (hp : Wide p) {n : Nat}
    (ok : Verifier.Sets.validCount (variant p hp) n) {x h}
    (reach : (SetsRom.program p hp n x).Reachable h) (hb : Boundary h) :
    (cert p hp n x).ε h ≤ Verifier.rawError (Indexed.atHistory (variant p hp) (depth n) h).numerator :=
  (cert_le p hp ok x h).trans (Indexed.cert_charge p hp ok x reach hb)

end MldsaGkr.Soundness.SetsFull
