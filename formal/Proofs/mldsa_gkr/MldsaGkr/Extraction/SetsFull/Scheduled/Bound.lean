import MldsaGkr.Extraction.Scheduled.Bound
import MldsaGkr.Extraction.SetsFull.Scheduled.Public
import MldsaGkr.Extraction.SetsFull.Scheduled.Guard

namespace MldsaGkr.Extraction.SetsFull.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.Protocol.Rom LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

noncomputable def errorWithLift (Q d : ℕ) (L : ℝ≥0∞) : ℝ≥0∞ :=
  let v := Soundness.SetsRom.QV p hp d
  ((Q + v : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((5 * (Q + v) : ℕ) : ℝ≥0∞) / 2 ^ 256) +
    L + (v : ℝ≥0∞) * (SetsBase.Scheduled.rootCount p hp d * (2 ^ 256 : ℝ≥0∞)⁻¹)

theorem simple_with_lift (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n) {Q : ℕ} (hQ : Q ≤ 2 ^ 128)
    (L : ℝ≥0∞) (limit : L ≤ 2⁻¹ ^ 173) :
    errorWithLift p hp Q (depth n) L + rpmError (Q + Soundness.SetsRom.QV p hp (depth n) * 4) ≤
      ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        5 * ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  let v := Soundness.SetsRom.QV p hp (depth n)
  let r := SetsBase.Scheduled.rootCount p hp (depth n)
  have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
  have hi := Proof.Sets.depth_le ok
  have hB := WhirExt.Sets.QV_add_le_B p hp ok
  have exp : max 15 (depth n + 2) ≤ 26 := by lia
  have hv : v ≤ 2^26 := (Nat.le_add_right _ 90).trans (hB.trans (Nat.pow_le_pow_right (by decide) exp))
  have hr : r ≤ 9 := by
    change (config (Profiles.schedule (variant p hp) (depth n))).length ≤ 9
    rw [WhirExt.Sets.levels_count p hp ok]
    lia
  have hA3 : ((Q + v : ℕ) : ℝ≥0∞) + 90 ≤ (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) := by
    have h : Q + v + 90 ≤ Q + 2 ^ max 15 (depth n + 2) := Nat.add_assoc .. ▸ Nat.add_le_add_left hB Q
    exact_mod_cast h
  have hHit : L ≤ 88 * (2 : ℝ≥0∞)⁻¹ ^ 128 := by
    exact limit.trans
      ((Common.inv_two_pow_le_of_le (by decide : 128 ≤ 173)).trans
        (le_mul_of_one_le_left (by exact zero_le) (by norm_num)))
  have hRoots : (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 128 := by
    have hn : v * r ≤ 2 ^ 128 := by
      exact (Nat.mul_le_mul hv hr).trans (by norm_num)
    calc (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹)
        = ((v * r : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
          rw [Nat.cast_mul, mul_assoc, ENNReal.inv_pow]
      _ ≤ (2 : ℝ≥0∞) ^ 128 * (2 : ℝ≥0∞)⁻¹ ^ (128 + 128) := by
          gcongr
          exact_mod_cast hn
      _ = (2 : ℝ≥0∞)⁻¹ ^ 128 := Common.two_pow_mul_inv_pow 128 128
  have hq : Q + v * 4 ≤ 2 ^ 129 :=
    calc Q + v * 4 ≤ 2 ^ 128 + v * 4 := Nat.add_le_add_right hQ _
      _ ≤ 2 ^ 129 := by lia
  have hR : rpmError (Q + v * 4) ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 :=
    calc rpmError (Q + v * 4)
        ≤ ((Q + v * 4 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 379 :=
          Common.sq_div_le_mul_inv_pow (k := 129) 379 hq
      _ ≤ (2 : ℝ≥0∞) ^ 129 * (2 : ℝ≥0∞)⁻¹ ^ (129 + 250) := by
          gcongr
          exact_mod_cast hq
      _ = (2 : ℝ≥0∞)⁻¹ ^ 250 := Common.two_pow_mul_inv_pow 129 250
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 128 := Common.inv_two_pow_le_of_le (by norm_num)
  have h5 : ((5 * (Q + v) : ℕ) : ℝ≥0∞) / 2 ^ 256 =
      5 * ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    rw [Nat.cast_mul, div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_ofNat]
  unfold errorWithLift
  dsimp only
  have ht : ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) = (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) := by norm_cast
  rw [ht]
  rw [h5]
  calc ((Q + v : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 128 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256) +
        L +
        (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        rpmError (Q + v * 4)
      = ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          (L +
            (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹) +
            rpmError (Q + v * 4)) := by ring
    _ ≤ ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          (88 * (2 : ℝ≥0∞)⁻¹ ^ 128 + (2 : ℝ≥0∞)⁻¹ ^ 128 + (2 : ℝ≥0∞)⁻¹ ^ 128) :=
        add_le_add le_rfl (add_le_add (add_le_add hHit hRoots) hR)
    _ = (((Q + v : ℕ) : ℝ≥0∞) + 90) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ ≤ (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
          5 * (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        have hA : ((Q + v : ℕ) : ℝ≥0∞) ≤ (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) := le_self_add.trans hA3
        gcongr

theorem innerEps_le_simple (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n) {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    SetsBase.Scheduled.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp (depth n) * 4) ≤
      ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        5 * ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  exact simple_with_lift p hp n tag hQ _ (WhirExt.Sets.liftErrorS_le p hp ((Verifier.Sets.count_depth _ _).mp tag).2)

alias one_le_innerSimple := Extraction.Scheduled.one_le_innerSimple

theorem innerExtractRpm_public_all (D : ExactDecoder) (n : ℕ)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n → Bridge.Sets.Record p) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Soundness.SetsRom.familyVerifier p hp n (dgOf p n a.1, a.2)}[
      z.1.2 = true ∧ ¬ PublicOut p n z.1.1.1
        (SetsBase.Scheduled.transcriptExtractIn p hp D (depth n) (dgOf p n z.1.1.1) z.2 z.1.1.2)] ≤
      ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        5 * ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  by_cases tag : Verifier.Sets.validCount (variant p hp) n
  · rcases le_or_gt Q (2 ^ 128) with hcap | hcap
    · exact (innerExtractRpm_public p hp D n tag hB).trans (innerEps_le_simple p hp n tag hcap)
    · exact (prEvent_le_one _).trans (one_le_innerSimple n hcap)
  · let f : ((Fin n → Bridge.Sets.Record p) × Proof) → Digest × Proof := fun a ↦ (dgOf p n a.1, a.2)
    have reject := rpm_accept_off_guard p hp tag (f <$> B)
    rw [runAdversaryThen_map, prEvent_map] at reject
    exact (prEvent_mono _ _ _ (fun z h ↦ h.1)).trans (reject.le.trans zero_le)

end MldsaGkr.Extraction.SetsFull.Scheduled
