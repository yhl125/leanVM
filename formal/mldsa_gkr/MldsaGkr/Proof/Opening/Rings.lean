import MldsaGkr.Proof.Opening.Claims

namespace MldsaGkr.Proof.Opening

open MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

/-- Both inner blocks begin at word zero. Only the ring-claim placement is read by the source. -/
private def lowLayout (μ v : Nat) : Layout :=
  ⟨0, 0, [], [], [], [], List.replicate (qkeccak+1) (some ⟨v, 0⟩), μ, rootRowWords 6, []⟩

private theorem placement (μ v : Nat) : (lowLayout μ v).placement qkeccak = ⟨v, 0⟩ := rfl

private theorem layoutHyp {μ h : Nat} (hfit : h+6 ≤ μ) :
    RingLayoutHyp (lowLayout μ (h+6)) h 0 where
  placement := placement ..
  aligned := dvd_zero _
  fits := by simpa [lowLayout] using Nat.pow_le_pow_right (by decide : 0 < 2) hfit

theorem placedBad {μ h : Nat} (hfit : h+6 ≤ μ) {pt : List E} (hpt : pt.length = h+6)
    (sv : Fin 64 → E) (c : RingResult → StackClaim)
    (hvalue : ∀ r, (c r).2 = r.1)
    (hweight : ∀ r x, x.length = μ →
      (⟨h+6, 0⟩ : Placement).eqAbove x * r.2 (x.take (h+6)) = (c r).1 x) :
    RingClaimBad (fun q : Column μ => slices h pt q) sv (fun r q => StackClaim.Holds μ (c r) q) pt := by
  intro q ch hch hq
  let r := ringResult pt sv ch
  have holds : StackClaim.Holds μ (ringSwitchClaim (lowLayout μ (h+6)) r.1 r.2) q := by
    unfold StackClaim.Holds ringSwitchClaim
    rw [placement]
    calc
      _ = ∑ i : Fin (2^μ), (c r).1 (boolPoint μ i) * ofK (q.values.getD i 0) :=
        Finset.sum_congr rfl fun i _ => congrArg (· * _) (hweight r _ (length_boolPoint μ i))
      _ = (c r).2 := hq
      _ = r.1 := hvalue r
  have hb : Ring.RingBad (List.ofFn sv) (fun i => sliceExt h (qkAt 0 q) pt i) ch :=
    ringClaimBad_stack (layoutHyp hfit) hpt sv q ch hch holds
  have hc : qkAt 0 q = fun i => q.values.getD i 0 := by
    funext i
    simp [qkAt, Vector.getD]
  rw [hc] at hb
  exact hb

end MldsaGkr.Proof.Opening
