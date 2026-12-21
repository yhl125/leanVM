import MldsaGkr.Proof.Opening.Sets.LevelPrices
import MldsaGkr.Proof.Opening.Budgets

namespace MldsaGkr.Proof.Opening.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant depth_le)

open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open MldsaGkr.Verifier (rawError)

theorem query_le (P : LevelCode) (t batch N : Nat)
    (hc : (P.A-1)^t * 2^192 ≤ (N-batch) * P.n^t) (hb : batch ≤ N) :
    eQuery P t + rawError batch ≤ rawError N :=
  MldsaGkr.Proof.Opening.query_le P t batch N hc hb

theorem opening_budget (p : Params) (hp : Wide p) {d : Nat}
    (ok : Verifier.Sets.DepthOK (variant p hp) d) {r : Price}
    (mem : r ∈ levelPrices (Profiles.schedule (variant p hp) d).levels) :
    r.margin ∧ r.numerator ≤ Security128.charge r.work r.numerator * 2^min r.work 64 ∧
      Security128.charge r.work r.numerator ≤ Profiles.roundedSum (Profiles.ledger (variant p hp) d) :=
  Profiles.all_prices (variant p hp) ok.1 (depth_le ok) (List.mem_append_right _ mem)

end MldsaGkr.Proof.Opening.Sets
