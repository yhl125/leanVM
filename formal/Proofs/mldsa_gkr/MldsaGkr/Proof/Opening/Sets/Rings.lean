import MldsaGkr.Proof.Opening.Sets.Claims
import MldsaGkr.Proof.Opening.Rings

namespace MldsaGkr.Proof.Opening.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)
open MldsaGkr.Verifier (RingResult claimA slices)
open Verifier.Sets (laneHeight claimB)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound

theorem placedBad {d h : Nat} (hfit : h+6 ≤ (17+d)) {pt : List E} (hpt : pt.length = h+6)
    (sv : Fin 64 → E) (c : RingResult → StackClaim)
    (hvalue : ∀ r, (c r).2 = r.1)
    (hweight : ∀ r x, x.length = (17+d) →
      (⟨h+6, 0⟩ : Placement).eqAbove x * r.2 (x.take (h+6)) = (c r).1 x) :
    RingClaimBad (fun q : Column (17+d) => slices h pt q) sv (fun r q => StackClaim.Holds (17+d) (c r) q) pt :=
  MldsaGkr.Proof.Opening.placedBad hfit hpt sv c hvalue hweight

theorem placedA {d : Nat} {pt : List E} (hpt : pt.length = 17+d) (sv : Fin 64 → E) :
    RingClaimBad (fun q : Column (17+d) => slices (d+11) pt q) sv
      (fun r q => StackClaim.Holds (17+d) (claimA r) q) pt := by
  apply placedBad (d := d) (h := d+11) (pt := pt) (by omega) (by omega) sv claimA (fun _ => rfl)
  intro r x hx
  rw [show d+11+6 = 17+d by omega]
  exact full_weight _ hx

theorem placedB (p : Params) (hp : Wide p) {d : Nat} {pt : List E}
    (hpt : pt.length = laneHeight (variant p hp) d + 6) (sv : Fin 64 → E) :
    RingClaimBad (fun q : Column (17+d) => slices (laneHeight (variant p hp) d) pt q) sv
      (fun r q => StackClaim.Holds (17+d) (claimB (variant p hp) d r) q) pt := by
  have fit : laneHeight (variant p hp) d + 6 ≤ 17+d := by
    have le : (Profiles.layout (variant p hp)).keccakLog ≤ 9 := by cases variant p hp <;> decide
    delta laneHeight
    omega
  apply placedBad fit hpt sv (claimB (variant p hp) d) (fun _ => rfl)
  exact fun _ _ _ => (low_weight _ _ _).symm

end MldsaGkr.Proof.Opening.Sets
