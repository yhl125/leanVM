import MldsaGkr.Verifier.Sets.Subject

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound

set_option genSizeOf false
set_option genInjectivity false

structure OodSeparation (v : Variant) (L n : Nat) (d : Digest) where
  step : Spec (oodFrag (depth n)) (fun _ => True) (fun claim h =>
    sep v n h ∧ (goodCand v n d h ∨ ¬ goodCand v n d h) ∧
    ∃ z y, oodPoint (17+depth n) h = some z ∧ oodAnswer (17+depth n) h = some y ∧
      claim = oodClaim (List.ofFn z) y)
    εmsg (oodError L (17+depth n)) (rawError ((layout v).degree*2^depth n))
  beforeAnswer : ∀ h₀ l k, (oodFrag (depth n)).Reach h₀ l →
    (oodFrag (depth n)).after l = some (.read k) → step.D h₀ l → sep v n (h₀++l)

theorem claim_order (v : Variant) (p : Nat) (a b : RingResult) (outside : StackClaim) :
    stackClaims v p a b outside = [claimB v p b, claimA a, outside] := rfl

end MldsaGkr.Verifier.Sets
