import MldsaGkr.Proof.Opening.Claims
import MldsaGkr.Proof.Sets.Verify
import MldsaGkr.Verifier.Sets.Premises

namespace MldsaGkr.Proof.Opening.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant depth_le)
open MldsaGkr.Verifier (RingResult claimA)
open Verifier.Sets
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound (IsMultiaffine)

variable (p : Params) (hp : Wide p)

/-- The stock ladder stops at total log thirty. -/
theorem inner_admissible {d : Nat} (ok : DepthOK (variant p hp) d) :
    LeanVM.Parameters.Whir.Admissible (17+d) 1 ↔ d ≤ 13 := by
  have := ok.1
  delta LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.minLogStack
    LeanVM.Parameters.Whir.maxLogStack
  omega

theorem scheduled_admissible {d : Nat} (ok : DepthOK (variant p hp) d) :
    Profiles.CheckedFor 17 d (Profiles.schedule (variant p hp) d) :=
  (Profiles.checked (variant p hp) ok.1 (depth_le ok)).1

theorem stackClaims_eq (d : Nat) (a b : RingResult) (outside : StackClaim) :
    stackClaims (variant p hp) d a b outside = [claimB (variant p hp) d b, claimA a, outside] :=
  claim_order (variant p hp) d a b outside

theorem inner_claims_multiaffine {d : Nat} (a b : RingResult) (ra ca rb cb z : List E) (y : E)
    (ha : a.2 = fun x => ringWeight ra x ca) (hb : b.2 = fun x => ringWeight rb x cb) :
    ∀ c ∈ stackClaims (variant p hp) d a b (oodClaim z y), IsMultiaffine (17+d) c.1 := by
  rw [stackClaims_eq]
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · let k := laneHeight (variant p hp) d + 6
    have hw : (claimB (variant p hp) d b).1 = fun x =>
        (⟨k, 0⟩ : Placement).eqAbove x * b.2 (x.take k) := funext (low_weight _ _)
    rw [hw, hb]
    exact Whir.Params.isMultiaffine_of_multilinear (isMultilinearFn_ringWeight _ ⟨k, 0⟩ rb cb)
  · change IsMultiaffine (17+d) a.2
    rw [ha]
    apply Whir.Params.isMultiaffine_of_multilinear
    intro x hx
    let w := fun t => ringWeight ra t ca
    calc
      _ = _ := (full_weight w hx).symm
      _ = _ := isMultilinearFn_ringWeight (17+d) ⟨17+d, 0⟩ ra ca x hx
      _ = _ := Finset.sum_congr rfl fun i _ =>
        congrArg (· * _) (full_weight w (length_boolPoint (17+d) i))
  · -- Only the last claim is independent of the ring placements.
    have h := MldsaGkr.Proof.Opening.inner_claims_multiaffine (p := d+1)
      a b ra ca rb cb z y ha hb (oodClaim z y) (by
        rw [MldsaGkr.Proof.Opening.stackClaims_eq]
        exact .tail _ (.tail _ (.head _)))
    convert h using 1
    omega

end MldsaGkr.Proof.Opening.Sets
