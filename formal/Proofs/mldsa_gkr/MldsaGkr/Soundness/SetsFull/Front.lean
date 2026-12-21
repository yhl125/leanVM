import MldsaGkr.Soundness.SetsFull.Rings
import MldsaGkr.Proof.Protocol.Indexed.FrontPrice

namespace MldsaGkr.Soundness.SetsFull
open Proof.Protocol

alias front_split := Indexed.front_split
noncomputable abbrev joinSpec := @Indexed.joinSpec
noncomputable abbrev ready := Indexed.ready
noncomputable abbrev frontSpec := @Indexed.frontSpec

end MldsaGkr.Soundness.SetsFull
