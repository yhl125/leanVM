import MldsaGkr.Soundness.SetsFull.GroupRows

namespace MldsaGkr.Soundness.SetsFull
open Profiles (Exchange)

theorem exchange_bill (w : Census.Weight) (es : List Exchange)
    (ok : ∀ e ∈ es, 0 < e.inputs ∧ 0 < e.draws) :
    Census.Earns w (es.flatMap Exchange.ops) (es.flatMap Exchange.fees)
      (Profiles.total w (es.map Exchange.pair)) :=
  Profiles.exchange_bill _ _ (List.all_eq_true.mpr fun e he => decide_eq_true (ok e he))

end MldsaGkr.Soundness.SetsFull
