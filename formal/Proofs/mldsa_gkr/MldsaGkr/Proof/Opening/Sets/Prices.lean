import MldsaGkr.Proof.Opening.Sets.Entry
import MldsaGkr.Proof.Opening.Prices

namespace MldsaGkr.Proof.Opening.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant depth_le)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

namespace Priced

/-- Exactly one authenticated query batch per level of the selected opening. -/
theorem opening_count (p : Params) (hp : Wide p) {d : Nat}
    (ok : Verifier.Sets.DepthOK (variant p hp) d) (cs : List StackClaim) {l a}
    (ret : (Profiles.openingFor 17 (Profiles.schedule (variant p hp) d) cs).after l = some (.ret a)) :
    queryCount l = (config (Profiles.schedule (variant p hp) d)).length := by
  have fit := (Profiles.commitment_rows (variant p hp) ok.1 (depth_le ok) cs).2.2.2
  rw [MldsaGkr.Proof.Opening.Priced.returnCount fit ret]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,count⟩ := Profiles.geometry (variant p hp) ok.1 (depth_le ok)
  exact count

end Priced
end MldsaGkr.Proof.Opening.Sets
