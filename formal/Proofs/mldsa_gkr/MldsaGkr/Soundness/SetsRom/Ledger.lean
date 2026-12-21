import MldsaGkr.Proof.Sets.Verify
import MldsaGkr.Profiles.Ledger
import MldsaGkr.Profiles.Queries
import MldsaGkr.Verifier.Sets.FixedTableSize

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (DepthOK)
open LeanVM.Protocol.EndToEnd.Sound (discount_le)
open scoped ENNReal

variable (p : Params) (hp : Wide p)

abbrev prices := Profiles.ledger (variant p hp)
abbrev S (d : Nat) := Profiles.rawSum (prices p hp d)
noncomputable abbrev ε := Verifier.Sets.ε (variant p hp)

theorem initial_bounds {d : Nat} (ok : DepthOK (variant p hp) d) :
    let l := (Profiles.schedule (variant p hp) d).ℓ₀
    pairs l * (17+d) ≤ 2^64 ∧ 513 * l ≤ 2^64 := by
  obtain ⟨_,_,_,lead,ring,_⟩ := Profiles.levels_ok (variant p hp) ok.1 (depth_le ok)
  dsimp only
  omega

theorem all_prices {d : Nat} (ok : DepthOK (variant p hp) d) {r : Price}
    (mem : r ∈ prices p hp d) : r.margin :=
  (Profiles.all_prices (variant p hp) ok.1 (depth_le ok) mem).1

theorem ledger_totals {d : Nat} (ok : DepthOK (variant p hp) d) :
    Profiles.AccountFacts (variant p hp) d ∧ Profiles.QueryFacts (variant p hp) d ∧
    ∀ w : Census.Weight, ((Profiles.events (variant p hp) d).map
      (fun r => w r.work r.numerator)).sum = Census.classWeight w (prices p hp d) :=
  ⟨Profiles.accounts _ ok.1 (depth_le ok), Profiles.query_bounds _ ok.1 (depth_le ok),
   Profiles.census_eq _ ok.1 (depth_le ok)⟩

theorem error_eq {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n) :
    ε p hp n = ⨆ r ∈ prices p hp (depth n),
      (2 : ℝ≥0∞)⁻¹ ^ min r.work 64 * (r.numerator / (Fintype.card LeanVM.Parameters.E : ℝ≥0∞)) := by
  delta ε Verifier.Sets.ε
  rw [Verifier.Sets.preflight_eq _ ok]
  rfl

theorem sharp_margin_every_n {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n) :
    ε p hp n ≤ 2⁻¹ ^ 128 := by
  rw [error_eq p hp ok]
  refine iSup_le fun r => iSup_le fun mem => ?_
  exact discount_le (min r.work 64) r.numerator
    (all_prices p hp ((Verifier.Sets.count_depth _ _).mp ok).2 mem)

end MldsaGkr.Soundness.SetsRom
