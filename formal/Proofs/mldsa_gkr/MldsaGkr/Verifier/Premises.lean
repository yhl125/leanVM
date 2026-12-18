import MldsaGkr.Verifier.Stability
import LeanVM.Protocol.EndToEnd.Front.RingFidelity

namespace MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

noncomputable def rawError (numerator : Nat) : ℝ≥0∞ := (numerator : ℝ≥0∞) / Fintype.card E
noncomputable def discounted (numerator grind : Nat) : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹ ^ grind * rawError numerator

structure OodSeparation (L : Nat) (n : Count) (p : Nat) (d : Digest) where
  step : Spec (oodFrag p) (fun _ => True) (fun claim h =>
    sep (16+p) h ∧ (goodCand n d h ∨ ¬ goodCand n d h) ∧
    ∃ z y, oodPoint (16+p) h = some z ∧ oodAnswer (16+p) h = some y ∧ claim = oodClaim (List.ofFn z) y)
    εmsg (oodError (L) (16+p)) (rawError (5720*2^p))
  beforeAnswer : ∀ h₀ l k, (oodFrag p).Reach h₀ l → (oodFrag p).after l = some (.read k) →
    step.D h₀ l → sep (16+p) (h₀++l)

abbrev RingResult := E × (List E → E)
noncomputable def slices {μ : Nat} (h : Nat) (pt : List E) (q : Column μ) (i : Fin 64) : E :=
  sliceExt h (fun x => q.values.getD x 0) pt i

def claimA (a : RingResult) : StackClaim := (a.2,a.1)
def claimB (p : Nat) (b : RingResult) : StackClaim :=
  (fun x => (x.drop (p+13)).foldl (fun v e => v * (1+e)) (b.2 (x.take (p+13))),b.1)

end MldsaGkr.Verifier
