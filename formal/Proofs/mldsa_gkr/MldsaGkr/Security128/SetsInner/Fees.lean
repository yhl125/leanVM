import MldsaGkr.Security128.SetsInner.Inner
import MldsaGkr.Security128.Sets.Outer
import MldsaGkr.Security128.Sets.Correspondence
import MldsaGkr.Security128.Fees

/-! Charges for three separate logs with the same whole-log cap. -/
namespace MldsaGkr.Security128.SetsInner

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK count_depth)
open MldsaGkr.Contraction.Sets
open LeanVM LeanVM.Protocol.EndToEnd LeanVM.Guest.Batch
open scoped ENNReal
set_option maxHeartbeats 2000000

variable (p : Params) (hp : Wide p)

noncomputable def total (d X : ℕ) : ℝ≥0∞ :=
  let T := ((X + allowance d : ℕ) : ℝ≥0∞)
  T * price (coefficient p hp d) + 3 * T^2 * 2⁻¹^255

private theorem amortize {T a b : ℕ} (pos : 1 ≤ T) :
    fee T a + price b ≤ fee T (a+b) := by
  have h : (1 : ℝ≥0∞) ≤ T := by exact_mod_cast pos
  calc fee T a + price b ≤ fee T a + T * price b :=
        add_le_add le_rfl (le_mul_of_one_le_left zero_le h)
    _ = fee T (a+b) := by delta fee price; rw [Nat.cast_add]; ring

private theorem one_proof {X v C T c L r : ℕ} (cap : X ≤ 2^128)
    (size : X+v+1 ≤ T) (calls : C ≤ verifierPermCalls) (roots : v*r ≤ 2^64) :
    logFee (X+v) (price c) + price L +
      (v : ℝ≥0∞)*(r*(2^256 : ℝ≥0∞)⁻¹) + rpmError (X+C) ≤ fee T (c+L+1+1) := by
  have pos : 1 ≤ T := by omega
  have h := (add_le_add (log_le (c := c) size le_rfl) (le_refl (price L))).trans (amortize pos)
  exact (add_le_add ((add_le_add h (root_hits roots)).trans (amortize pos))
    (rpm_transfer cap calls)).trans (amortize pos)

theorem outer_fee {d X} (ok : DepthOK (variant p hp) d) (cap : X ≤ 2^128) :
    Outer.soundnessErrorAS X + rpmError (X + verifierPermCalls) ≤
      fee (X + allowance d) (Outer.units + 2^19 + 1 + 1) := by
  have size := (accounts p hp ok).2.1
  exact one_proof (r := Sound.rootCap) cap (by omega) le_rfl Sets.Outer.verifier_cost.2.2.1

theorem inner_fee {n X} (tag : Verifier.Sets.validCount (variant p hp) n) (cap : X ≤ 2^128) :
    let d := depth n
    let v := Soundness.SetsRom.QV p hp d
    innerRom p hp n X + rpmError (X + v * 4) ≤
      fee (X + allowance d)
        (subtotal p hp d + WhirExt.roundListSumS (Profiles.schedule (variant p hp) d) + 1 + 1) := by
  obtain ⟨_,_,extra,_,roots,calls,_⟩ := accounts p hp ((count_depth _ _).mp tag).2
  exact one_proof cap (by omega) calls roots

theorem splice_fee {d X} {im : Image} (ok : DepthOK (variant p hp) d)
    (image : CommonImage im) (cap : X ≤ 2^128) :
    let v := batchingQueryBound im.bytecode 17
    logFee (X+v) (batchε 17) + rpmError (X+v*2^32) ≤ fee (X+allowance d) (99+1) := by
  obtain ⟨_,_,queries,calls,_,_⟩ := Sets.splice_cost image
  have b := (accounts p hp ok).2.1
  have size : X + batchingQueryBound im.bytecode 17 + 1 ≤ X + allowance d := by omega
  have cost : batchε 17 ≤ price 99 :=
    mul_le_mul_left (Nat.cast_le.mpr (by decide : max (2*17-3) 2 ≤ (99:ℕ))) _
  exact (add_le_add (log_le size cost) (rpm_transfer cap calls)).trans (amortize (by omega))

/-- Applying the common image and child bounds to a decoded execution requires correspondence. -/
theorem execution_fees {α : Type} {g : Program} {vm : Machine α} {a : Node}
    (h : Implements g vm) (run : executes g vm a) {d} (ok : DepthOK (variant p hp) d) :
    let v := batchingQueryBound g.image.bytecode 17
    a.children.length < 17 ∧ (a.children.map Child.summary).length < 17 ∧
    totalSlots a ≤ 214748364 ∧ v = 279 ∧ 31 + 2 * Nat.log2 g.image.bytecode.length ≤ 99 ∧
    Outer.units = 15959808721184167654 ∧ verifierQueries = 12770 ∧
    max verifierQueries (max (Soundness.SetsRom.QV p hp d) v) + 1 ≤ allowance d := by
  obtain ⟨x,hx,hd,_⟩ := run
  have nc := Sets.Contract.single_NC g vm h x hx
  rw [hd] at nc
  obtain ⟨_,⟨_,checked⟩,_⟩ := nc
  obtain ⟨children,stream,slots⟩ := Sets.child_bounds checked
  obtain ⟨_,queries,lim,_,_,units⟩ := Sets.splice_cost h.bound
  obtain ⟨eq,size,_⟩ := accounts p hp ok
  exact ⟨children,stream,slots,queries,units,Sets.Outer.target.2.2.2.1,
    Sets.Outer.verifier_cost.1,by omega⟩

theorem three_fees (d X : ℕ) :
    let T := X + allowance d
    fee T (Outer.units + 2^19 + 1 + 1) +
      fee T (subtotal p hp d + WhirExt.roundListSumS (Profiles.schedule (variant p hp) d) + 1 + 1) +
      fee T (99+1) = total p hp d X := by
  delta total fee price coefficient Profiles.coefficient Profiles.coefficientFor subtotal Soundness.SetsRom.prices
  dsimp only
  push_cast
  ring

theorem large_log {X : ℕ} (d : ℕ) (large : 2^128 < X) : 1 ≤ total p hp d X := by
  have h : 2^255 ≤ 3*(X+allowance d)^2 := by
    have : (2^128)^2 ≤ (X+allowance d)^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  exact le_add_left (Common.one_le_mul_inv_two_pow (by exact_mod_cast h))

end MldsaGkr.Security128.SetsInner
