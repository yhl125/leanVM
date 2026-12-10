import MldsaGkr.Extraction.Scheduled.Public
import MldsaGkr.Extraction.Scheduled.Guard
import LeanVM.Protocol.LeanVMSoundAS

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open LeanVM LeanVM.Rpm OracleComp OracleSpec
open scoped ENNReal
open MldsaGkr.Bridge.StatementTree (Record)

theorem innerEps_le_simple (n : ℕ) (tag : validCount n) {Q : ℕ} (hQ : Q ≤ 2 ^ 128) :
    epsRomIn n Q + rpmError (Q + QV (generated (depth n)) * 4) ≤
      ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        5 * ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  let v := QV (generated (depth n))
  let r := rootCount (depth n)
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; lia
  have hB := WhirExt.QV_add_le_B lo hi
  have exp : max 15 (depth n + 2) ≤ 26 := by lia
  have hv : v ≤ 2^26 := (Nat.le_add_right _ 90).trans (hB.trans (Nat.pow_le_pow_right (by decide) exp))
  have hr : r ≤ 9 := by
    dsimp only [r, rootCount]
    rw [WhirExt.levels_count lo hi]
    lia
  have hA3 : ((Q + v : ℕ) : ℝ≥0∞) + 90 ≤ (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) := by
    have h : Q + v + 90 ≤ Q + 2 ^ max 15 (depth n + 2) := Nat.add_assoc .. ▸ Nat.add_le_add_left hB Q
    exact_mod_cast h
  have hHit : WhirExt.liftErrorS (generated (depth n)) + (2 : ℝ≥0∞)⁻¹ ^ 122 ≤ 88 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by
    have e122 : (2 : ℝ≥0∞)⁻¹ ^ 122 = 2 ^ 3 * (2 : ℝ≥0∞)⁻¹ ^ 125 :=
      (Common.two_pow_mul_inv_pow 3 122).symm
    calc WhirExt.liftErrorS (generated (depth n)) + (2 : ℝ≥0∞)⁻¹ ^ 122
        ≤ 80 * (2 : ℝ≥0∞)⁻¹ ^ 125 + 2 ^ 3 * (2 : ℝ≥0∞)⁻¹ ^ 125 :=
          add_le_add (WhirExt.liftErrorS_le lo hi) e122.le
      _ = 88 * (2 : ℝ≥0∞)⁻¹ ^ 125 := by ring
  have hRoots : (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
      (2 : ℝ≥0∞)⁻¹ ^ 125 := by
    have hn : v * r ≤ 2 ^ 131 := by
      exact (Nat.mul_le_mul hv hr).trans (by norm_num)
    calc (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹)
        = ((v * r : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
          rw [Nat.cast_mul, mul_assoc, ENNReal.inv_pow]
      _ ≤ (2 : ℝ≥0∞) ^ 131 * (2 : ℝ≥0∞)⁻¹ ^ (131 + 125) := by
          gcongr
          exact_mod_cast hn
      _ = (2 : ℝ≥0∞)⁻¹ ^ 125 := Common.two_pow_mul_inv_pow 131 125
  have hq : Q + v * 4 ≤ 2 ^ 129 :=
    calc Q + v * 4 ≤ 2 ^ 128 + v * 4 := Nat.add_le_add_right hQ _
      _ ≤ 2 ^ 129 := by lia
  have hR : rpmError (Q + v * 4) ≤ (2 : ℝ≥0∞)⁻¹ ^ 125 :=
    calc rpmError (Q + v * 4)
        ≤ ((Q + v * 4 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 379 :=
          Common.sq_div_le_mul_inv_pow (k := 129) 379 hq
      _ ≤ (2 : ℝ≥0∞) ^ 129 * (2 : ℝ≥0∞)⁻¹ ^ (129 + 250) := by
          gcongr
          exact_mod_cast hq
      _ = (2 : ℝ≥0∞)⁻¹ ^ 250 := Common.two_pow_mul_inv_pow 129 250
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 125 := Common.inv_two_pow_le_of_le (by norm_num)
  have h5 : ((5 * (Q + v) : ℕ) : ℝ≥0∞) / 2 ^ 256 =
      5 * ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    rw [Nat.cast_mul, div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_ofNat]
  unfold epsRomIn innerErrorRom
  dsimp only
  have ht : ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) = (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) := by norm_cast
  rw [ht]
  rw [h5]
  calc ((Q + v : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256) +
        (WhirExt.liftErrorS (generated (depth n)) + (2 : ℝ≥0∞)⁻¹ ^ 122) +
        (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹) +
        rpmError (Q + v * 4)
      = ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          ((WhirExt.liftErrorS (generated (depth n)) + (2 : ℝ≥0∞)⁻¹ ^ 122) +
            (v : ℝ≥0∞) * (r * (2 ^ 256 : ℝ≥0∞)⁻¹) +
            rpmError (Q + v * 4)) := by ring
    _ ≤ ((Q + v : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 +
          (88 * (2 : ℝ≥0∞)⁻¹ ^ 125 + (2 : ℝ≥0∞)⁻¹ ^ 125 + (2 : ℝ≥0∞)⁻¹ ^ 125) :=
        add_le_add le_rfl (add_le_add (add_le_add hHit hRoots) hR)
    _ = (((Q + v : ℕ) : ℝ≥0∞) + 90) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * ((Q + v : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ ≤ (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
          5 * (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
        have hA : ((Q + v : ℕ) : ℝ≥0∞) ≤ (Q + 2 ^ max 15 (depth n + 2) : ℝ≥0∞) := le_self_add.trans hA3
        gcongr

theorem one_le_innerSimple (n : ℕ) {Q : ℕ} (hQ : 2 ^ 128 < Q) :
    1 ≤ ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        5 * ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  apply le_add_right
  apply Common.one_le_mul_inv_two_pow
  exact_mod_cast (show 2 ^ 125 ≤ Q + 2 ^ max 15 (depth n + 2) by lia)

theorem innerExtractRpm_public_all (D : NearDecoder) (n : ℕ)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        MldsaGkr.familyVerifier n (scheduleFor n) (dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ PublicOut n z.1.1.1
        (transcriptExtractIn D (depth n) (dgOf n z.1.1.1) z.2 z.1.1.2)] ≤
      ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
        5 * ((Q + 2 ^ max 15 (depth n + 2) : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  by_cases tag : validCount n
  · rcases le_or_gt Q (2 ^ 128) with hcap | hcap
    · exact (innerExtractRpm_public D n tag hB).trans (innerEps_le_simple n tag hcap)
    · exact (prEvent_le_one _).trans (one_le_innerSimple n hcap)
  · let f : ((Fin n → Record) × Proof) → Digest × Proof := fun a ↦ (dgOf n a.1, a.2)
    have reject := rpm_accept_off_guard tag (f <$> B)
    rw [runAdversaryThen_map, prEvent_map] at reject
    exact (prEvent_mono _ _ _ (fun z h ↦ h.1)).trans (reject.le.trans zero_le)

end MldsaGkr.Extraction.Scheduled
