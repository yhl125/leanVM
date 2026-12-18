import MldsaGkr.Security128.Inner
import MldsaGkr.Security128.Outer
import MldsaGkr.Security128.Splice

/-! Three separate logs, indexed by a common upper bound on adversary cost. -/
namespace MldsaGkr.Security128
open LeanVM LeanVM.Parameters LeanVM.Protocol.EndToEnd LeanVM.Guest.Batch
open MldsaGkr.Extraction.Scheduled
open scoped ENNReal
set_option maxHeartbeats 2000000

noncomputable def fee (T c : ℕ) : ℝ≥0∞ :=
  (T : ℝ≥0∞) * price c + (T : ℝ≥0∞)^2 * 2⁻¹^255

noncomputable def total (p X : ℕ) : ℝ≥0∞ :=
  let T := ((X + allowance p : ℕ) : ℝ≥0∞)
  T * price (coefficient p) + 3 * T^2 * 2⁻¹^255

theorem root_hits {v r : ℕ} (h : v*r ≤ 2^64) :
    (v : ℝ≥0∞) * (r * (2^256 : ℝ≥0∞)⁻¹) ≤ price 1 := by
  rw [← mul_assoc, ← Nat.cast_mul, ENNReal.inv_pow, price, Nat.cast_one, one_mul]
  calc ((v*r : ℕ) : ℝ≥0∞) * 2⁻¹^256
      ≤ (2 : ℝ≥0∞)^64 * 2⁻¹^(64+192) := by gcongr; exact_mod_cast h
    _ = _ := Common.two_pow_mul_inv_pow 64 192

theorem rpm_transfer {X C : ℕ} (cap : X ≤ 2^128) (calls : C ≤ verifierPermCalls) :
    rpmError (X+C) ≤ price 1 := by
  have h : X+C ≤ 2^129 := by
    unfold verifierPermCalls verifierQueries at calls
    omega
  rw [price, Nat.cast_one, one_mul]
  calc rpmError (X+C)
      ≤ ((X+C : ℕ) : ℝ≥0∞) * 2⁻¹^379 := Common.sq_div_le_mul_inv_pow (k := 129) 379 h
    _ ≤ (2 : ℝ≥0∞)^129 * 2⁻¹^(129+250) := by gcongr; exact_mod_cast h
    _ = (2 : ℝ≥0∞)⁻¹^250 := Common.two_pow_mul_inv_pow 129 250
    _ ≤ _ := Common.inv_two_pow_le_of_le (by decide)

theorem log_le {N T c : ℕ} {e : ℝ≥0∞} (size : N+1 ≤ T) (cost : e ≤ price c) :
    logFee N e ≤ fee T c := by
  have h : N * (N+1) ≤ T^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) size
  unfold logFee fee
  rw [div_eq_mul_inv, ENNReal.inv_pow]
  exact add_le_add (mul_le_mul' (Nat.cast_le.mpr (by omega : N ≤ T)) cost)
    (mul_le_mul_left (by exact_mod_cast h : ((N*(N+1) : ℕ) : ℝ≥0∞) ≤ (T : ℝ≥0∞)^2) _)

private theorem amortize {T a b : ℕ} (pos : 1 ≤ T) :
    fee T a + price b ≤ fee T (a+b) := by
  have h : (1 : ℝ≥0∞) ≤ T := by exact_mod_cast pos
  calc fee T a + price b ≤ fee T a + T * price b :=
        add_le_add le_rfl (le_mul_of_one_le_left zero_le h)
    _ = fee T (a+b) := by unfold fee price; rw [Nat.cast_add]; ring

private theorem one_proof {X v C T c L r : ℕ} (cap : X ≤ 2^128)
    (size : X+v+1 ≤ T) (calls : C ≤ verifierPermCalls) (roots : v*r ≤ 2^64) :
    logFee (X+v) (price c) + price L +
      (v : ℝ≥0∞)*(r*(2^256 : ℝ≥0∞)⁻¹) + rpmError (X+C) ≤ fee T (c+L+1+1) := by
  have pos : 1 ≤ T := by omega
  have h := (add_le_add (log_le (c := c) size le_rfl) (le_refl (price L))).trans (amortize pos)
  exact (add_le_add ((add_le_add h (root_hits roots)).trans (amortize pos))
    (rpm_transfer cap calls)).trans (amortize pos)

theorem outer_fee {p X : ℕ} (lo : 4 ≤ p) (hi : p ≤ 24) (cap : X ≤ 2^128) :
    Outer.soundnessErrorAS X + rpmError (X + verifierPermCalls) ≤
      fee (X + allowance p) (Outer.units + 2^19 + 1 + 1) := by
  have hv : verifierQueries + 1 ≤ allowance p := by interval_cases p <;> decide
  apply one_proof (r := Sound.rootCap) cap _ le_rfl
  · exact (Nat.mul_le_mul_left verifierQueries rootCap_le).trans (by decide)
  · omega

theorem inner_fee {n X : ℕ} (tag : validCount n) (cap : X ≤ 2^128) :
    let p := depth n
    let v := QV (generated p)
    innerRom n X + rpmError (X + v * 4) ≤
      fee (X + allowance p) (subtotal p + WhirExt.roundListSumS (generated p) + 1 + 1) := by
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; omega
  obtain ⟨a,b,c,_⟩ := accounts lo hi
  have roots : rootCount (depth n) ≤ 9 := by
    simpa only [rootCount,config,List.length_map] using (plain128 lo hi).2.2.2.1
  have v : QV (generated (depth n)) ≤ 2^26 := by omega
  exact one_proof (r := rootCount (depth n)) cap (by omega)
    ((Nat.mul_le_mul_right 4 v).trans (by decide))
    ((Nat.mul_le_mul v roots).trans (by decide))

theorem splice_fee {p X : ℕ} {image : List K} (lo : 4 ≤ p) (hi : p ≤ 24)
    (dim : Nat.log2 image.length ≤ 34) (cap : X ≤ 2^128) :
    let v := batchingQueryBound image 17
    logFee (X+v) (batchε 17) + rpmError (X+v*2^32) ≤ fee (X+allowance p) (99+1) := by
  have h := (splice_cost dim).1
  have b := (accounts lo hi).2.1
  have size : X + batchingQueryBound image 17 + 1 ≤ X + allowance p := by omega
  have cost : batchε 17 ≤ price 99 :=
    mul_le_mul_left (Nat.cast_le.mpr (by decide : max (2*17-3) 2 ≤ (99:ℕ))) _
  exact (add_le_add (log_le size cost) (rpm_transfer cap
    ((Nat.mul_le_mul_right (2^32) h).trans (by decide)))).trans (amortize (by omega))

theorem three_fees (p X : ℕ) :
    let T := X + allowance p
    fee T (Outer.units + 2^19 + 1 + 1) +
      fee T (subtotal p + WhirExt.roundListSumS (generated p) + 1 + 1) +
      fee T (99+1) = total p X := by
  dsimp only [fee, total, price, coefficient]
  push_cast
  ring

theorem large_log {X : ℕ} (p : ℕ) (large : 2^128 < X) : 1 ≤ total p X := by
  have h : 2^255 ≤ 3*(X+allowance p)^2 := by
    have : (2^128)^2 ≤ (X+allowance p)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact le_add_left (Common.one_le_mul_inv_two_pow (by exact_mod_cast h))

end MldsaGkr.Security128
