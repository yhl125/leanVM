import MldsaGkr.Proof.Opening.Sets.Prices
import MldsaGkr.Proof.Opening.LevelPrices

namespace MldsaGkr.Proof.Opening.Sets.Priced
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound

abbrev LadderPrices := MldsaGkr.Proof.Opening.Priced.LadderPrices

variable (p : Params) (hp : Wide p) {d : Nat}

/-- Use the selected codes, retaining the level and commitment indices of the run. -/
theorem levels {cap : Nat → Nat → ENNReal} {w : List E → E} {ℓ₀ : Nat} {ε : ENNReal}
    {hw : IsMultiaffine (17+d) w} {hℓ : ℓ₀ ≤ 17+d}
    {rb : ∀ j, RoundBounds (codes (Profiles.schedule (variant p hp) d) j) ε}
    (hF : ∀ i, 1 ≤ (codes (Profiles.schedule (variant p hp) d) i).ℓ →
      eFold (codes (Profiles.schedule (variant p hp) d) i) (rb i).mca ≤ cap i 0)
    (hT : ∀ j, eTail ≤ cap j 0)
    (cfg : List LeanVM.Parameters.Whir.Level) (i pre : Nat) {hA B hB st}
    (prices : LadderPrices cap (codes (Profiles.schedule (variant p hp) d)) i cfg) :
    Priced cap i (levelsSpec hw hℓ rb cfg i pre hA B hB st) :=
  MldsaGkr.Proof.Opening.Priced.levels hF hT cfg i pre prices

end MldsaGkr.Proof.Opening.Sets.Priced
