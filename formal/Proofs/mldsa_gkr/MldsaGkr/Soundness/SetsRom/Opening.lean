import MldsaGkr.Soundness.SetsRom.History
import MldsaGkr.Proof.Opening.Sets.Budgets
import MldsaGkr.Soundness.OpeningPrices

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound

variable (p : Params) (hp : Wide p) {d : Nat}

theorem opening_eq (d : Nat) (cs : List StackClaim) :
    openingG p hp d cs = MldsaGkr.openingG (Profiles.suffixSchedule (variant p hp) d) cs := by
  delta openingG Verifier.Sets.openingG MldsaGkr.openingG
  rw [show 17+d = 16+(d+1) by omega]
  rfl

/-- Transport the specification and its price witness together, keeping the very
    same trace, level codes and list bound. The front still has depth d. -/
noncomputable def pricedOpening (ok : DepthOK (variant p hp) d) (cs : List StackClaim) :
    (∀ c ∈ cs, IsMultiaffine (17+d) c.1) → ∀ Bad : Column (17+d) → Prop,
    {S : Spec (openingG p hp d cs)
        (fun h => StackedPre (17+d) 1 ((codes p hp d 0).A) cs Bad (commits h))
        (fun tr h => traceGood (codes p hp d) 0 (lvl0Pred (17+d) Bad) tr (commits h))
        εmsg (eBatch cs.length (Profiles.schedule (variant p hp) d).ℓ₀) 0 //
      Proof.Opening.Priced (MldsaGkr.levelCap (Profiles.schedule (variant p hp) d)) 0 S} := by
  rw [opening_eq, show 17+d = 16+(d+1) by omega]
  intro hm Bad
  have hs := suffix_checked p hp ok
  exact ⟨MldsaGkr.stackedSpec hs cs hm Bad, MldsaGkr.stacked_price hs cs hm Bad⟩

noncomputable def stackedSpec (ok : DepthOK (variant p hp) d) (cs : List StackClaim)
    (hm : ∀ c ∈ cs, IsMultiaffine (17+d) c.1) (Bad : Column (17+d) → Prop) :=
  (pricedOpening p hp ok cs hm Bad).val

end MldsaGkr.Soundness.SetsRom
