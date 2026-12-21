import MldsaGkr.Soundness.SetsFull.CensusWhir

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Proof.Sets (depth_le)
open MldsaGkr.Census (Weight Earns classWeight)
open Profiles (Exchange exchanges layout)
open scoped ENNReal

variable (p : Params) (hp : Wide p) {n : Nat}

theorem census_eq (ok : Verifier.Sets.validCount (variant p hp) n) (b : Nat) (w : Weight) :
    let v := variant p hp
    ((Profiles.eventsFor v (depth n) b).map (fun r => w r.work r.numerator)).sum =
      classWeight w (Profiles.pricesFor (17+depth n) (Profiles.front v (depth n))
        (Profiles.schedule v (depth n)) b) :=
  Profiles.census_eq_for _ (depth_ge n) (depth_le ((Verifier.Sets.count_depth _ _).mp ok).2) b w

theorem transcript_sum (ok : Verifier.Sets.validCount (variant p hp) n) :
    let rows := Profiles.events (variant p hp) (depth n)
    (rows.map Occurrence.numerator).sum = SetsRom.S p hp (depth n) ∧
    (rows.map (fun r => Security128.charge r.work r.numerator)).sum =
      Profiles.roundedSum (SetsRom.prices p hp (depth n)) :=
  ⟨(Proof.Protocol.Indexed.census _ ((Verifier.Sets.count_depth _ _).mp ok).2).1,
   (Proof.Protocol.Indexed.census _ ((Verifier.Sets.count_depth _ _).mp ok).2).2.1⟩

theorem occurrence_discount (ok : Verifier.Sets.validCount (variant p hp) n) {r}
    (mem : r ∈ Profiles.events (variant p hp) (depth n)) :
    2⁻¹ ^ min r.work 64 * Verifier.rawError r.numerator ≤ SetsRom.ε p hp n := by
  obtain ⟨c,hc,g,num,_⟩ := Profiles.occurrence_class _ (depth_ge n)
    (depth_le ((Verifier.Sets.count_depth _ _).mp ok).2) mem
  rw [←g,←num,SetsRom.error_eq p hp ok]
  exact le_iSup_of_le c (le_iSup_of_le hc le_rfl)

theorem coefficient_floor (ok : Verifier.Sets.validCount (variant p hp) n) :
    let v := variant p hp
    Profiles.coefficient v (depth n) ≤ (Profiles.data v).worst ∧
    (Profiles.coefficient v (depth n) = (Profiles.data v).worst ↔ 129 ≤ n ∧ n ≤ 256) ∧
    2^65 < (Profiles.data v).worst ∧ (Profiles.data v).worst ≤ 2^66 :=
  Profiles.peak _ ⟨ok.1, ((Verifier.Sets.native_preflight _ _).mp ok).2.1⟩

end MldsaGkr.Soundness.SetsFull
