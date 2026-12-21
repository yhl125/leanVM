import MldsaGkr.Verifier.Sets.Size
import MldsaGkr.FixedTableSize
import MldsaGkr.Profiles.Certified

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open LeanVM.Parameters LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal

theorem fixed_domain (v : Variant) {n p : Nat} (ok : validSize n p = true) :
    validCount v n ∧ p = depth n ∧ 4 ≤ p ∧ p ≤ 12 := by
  obtain ⟨⟨lo,hi⟩,rfl⟩ := (validSize_iff ..).mp ok
  have cap : 4096 ≤ maxCount v := by cases v <;> decide
  exact ⟨⟨lo,hi.trans cap⟩,rfl,depth_ge n,(depth_le_iff n 12).mpr ⟨by decide,hi⟩⟩

def deployedGood (v : Variant) (n p : Nat) (d g) :=
  validSize n p = true ∧ GoodSet (params v) n d g

theorem deployed_relation_fips_every_n (v : Variant) (n : Nat) (hn : 1 ≤ n) (p : Nat)
    (rows : Fin n → Bridge.Sets.Record (params v)) {g : Bridge.Sets.Stack (2 ^ depth n)}
    (hg : deployedGood v n p (digestOfSet (params v) n rows) g) :
    (DecodedInternalAllSet (params v) n g ∧
      digestDecodedSet (params v) n g = digestOfSet (params v) n rows) ∧
    (PublicMatchesAndVerifiesSet (params v) n rows g ∨ StatementPathCollisionSet (params v) n rows g) :=
  relation_fips_set _ (wide v) n hn
    ((native_preflight v n).mp (fixed_domain v hg.1).1).2.1 rows g hg.2

noncomputable def ε (v : Variant) (n : Nat) : ℝ≥0∞ :=
  match preflight v n with
  | none => 0
  | some s =>
    ⨆ r ∈ Profiles.pricesFor (17+depth n) (Profiles.front v (depth n)) s s.ℓ₀,
      (2 : ℝ≥0∞)⁻¹ ^ min r.work 64 * (r.numerator / (Fintype.card E : ℝ≥0∞))

theorem sharp_margin_every_n (v : Variant) (n : Nat) : ε v n ≤ 2⁻¹ ^ 128 := by
  unfold ε
  cases ok : preflight v n with
  | none => exact zero_le
  | some s =>
    obtain ⟨hp,cap,_,rfl⟩ := preflight_checked ok
    refine iSup_le fun r => iSup_le fun mem => ?_
    exact discount_le (min r.work 64) r.numerator
      (Profiles.all_prices v hp.1 (by omega) (r := r) mem).1

theorem deployed_sharp_margin_every_n (v : Variant) (n p : Nat) :
    deployedBound n p (ε v n) ≤ 2⁻¹ ^ 128 := by
  delta deployedBound
  split
  · exact sharp_margin_every_n v n
  · exact zero_le

end MldsaGkr.Verifier.Sets
