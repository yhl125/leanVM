import MldsaGkr.Soundness.SetsRom.Opening

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open LeanVM.Protocol.Verifier

variable (p : Params) (hp : Wide p) {d : Nat}

abbrev levelCost (d : Nat) := MldsaGkr.levelCost (Profiles.schedule (variant p hp) d)
noncomputable abbrev levelCap (d : Nat) := MldsaGkr.levelCap (Profiles.schedule (variant p hp) d)

theorem stacked_price (ok : DepthOK (variant p hp) d) (cs : List StackClaim) (hm Bad) :
    Proof.Opening.Priced (levelCap p hp d) 0 (stackedSpec p hp ok cs hm Bad) :=
  (pricedOpening p hp ok cs hm Bad).property

theorem level_budget (ok : DepthOK (variant p hp) d) {r : Price}
    (mem : r ∈ levelPrices (Profiles.schedule (variant p hp) d).levels) :
    r.margin ∧ r.numerator ≤ Security128.charge r.work r.numerator * 2^min r.work 64 ∧
    Security128.charge r.work r.numerator ≤ Profiles.roundedSum (prices p hp d) :=
  Proof.Opening.Sets.opening_budget p hp ok mem

theorem opening_count (ok : DepthOK (variant p hp) d) (cs : List StackClaim) {l a}
    (ret : (Profiles.openingFor 17 (Profiles.schedule (variant p hp) d) cs).after l = some (.ret a)) :
    Proof.Opening.queryCount l = (config (Profiles.schedule (variant p hp) d)).length :=
  Proof.Opening.Sets.Priced.opening_count p hp ok cs ret

end MldsaGkr.Soundness.SetsRom
