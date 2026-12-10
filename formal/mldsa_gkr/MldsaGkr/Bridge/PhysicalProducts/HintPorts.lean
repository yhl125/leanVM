import MldsaGkr.Bridge.PhysicalGadgets.Response
import MldsaGkr.Bridge.PhysicalProducts.Emitter

namespace MldsaGkr.Bridge.PhysicalProducts
open MldsaGkr.Rows MLDSA.Lemmas.ZEncoding

open PhysicalGadgets.Affine

attribute [local cbv_opaque] Bool.and Bool.not Bool.beq

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem hd_ports (c pub : Nat → Bool) :
    let ps := ((HintDecode c pub).read c 48).2
    (port "active" ps).headD false = parity c 72 8 false ∧
    port "poly" ps = [parity c 48 24 true, parity c 56 8 true] ∧
    port "y" ps = wires c 32 8 := by
  cbv
  simp only [List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals
    apply inj
    simp only [beqZ, notZ, show z true = 1 from rfl, show z false = 0 from rfl]
    grind

end MldsaGkr.Bridge.PhysicalProducts
