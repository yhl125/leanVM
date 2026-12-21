import LeanVM.KernelRfl
import MldsaGkr.Proof.Protocol.Physical.RowForms

namespace MldsaGkr.Proof.Protocol.Physical.Row
open Profiles (Variant)
open MldsaGkr.Verifier (ConstraintTable)
open Verifier.Sets
open Bridge.Sets
open Bridge.ConstraintWiring (Pointwise)
open Reduction.RowConstraints (Wire pointwise_checks)
open Reduction.Sets (Cubes)
open Rows Rows.Parametric
variable (v : Variant)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000 in
theorem entries_bit (t : ConstraintTable) (c u : Nat → Bool) :
    ((template (params v) t c u).residuals
      (wires c (primary (params v) t) (gates (params v) t))).map Prod.fst =
      some ((entries v t).map (Wire.bit c u)) := by
  cases v <;> cases t <;> kernel_rfl

def column (x : View) (t : ConstraintTable) (r c : Nat) :=
  bitAt x (columnOffset v t r c)

def At (x : View) (t : ConstraintTable) (r : Nat) :=
  let c := column v x t r
  Pointwise (template (params v) t c (publicBit v t r))
    (wires c (primary (params v) t) (gates (params v) t))

theorem rowAt_iff (x : View) (t : ConstraintTable) (r : Nat) :
    At v x t r ↔ ∀ w ∈ entries v t, w.bit (column v x t r) (publicBit v t r) = false := by
  delta At
  rw [pointwise_checks, entries_bit]
  simp

theorem sb_column (x : View) (r : Nat) (k : Fin 256) :
    column v x .sb (256*r+k.val) =
      shared 11 (sj (params v) x r) (sb (params v) x r k) := by
  funext c
  have h : (256*r+k.val)/256 = r := by omega
  cases v <;> by_cases hc : c < 11
  all_goals
    delta column columnOffset shared
    dsimp only
    first
    | rw [ite_eq_left (by exact hc),ite_eq_left rfl,h,ite_eq_left hc]
    | rw [ite_eq_right (by exact hc),ite_eq_right hc]
    rfl

theorem hd_column (x : View) (s : Fin 128) :
    column v x .hd s.val = shared (8*(params v).k) (he (params v) x) (hd (params v) x s) := by
  funext c
  have size : (tableData v .hd).views = 8*(params v).k := by cases v <;> rfl
  delta column columnOffset shared
  dsimp only
  rw [size]
  split
  · rw [ite_eq_right (by decide : (.hd : ConstraintTable) ≠ .sb)]
    cases v <;> rfl
  · cases v <;> rfl

theorem sb_public (r : Nat) (k : Fin 256) :
    publicBit v .sb (256*r+k.val) = sparsePublic (params v) r k := by
  funext b
  delta publicBit sparsePublic
  split
  · rename_i h
    have eq : (256*r+k.val)%2^8 = k.val := by omega
    have e := congrArg (fun n => Nat.testBit n b) eq
    simpa only [Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and] using e
  · have ht : (params v).τ ≤ 256 := by cases v <;> decide
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq]
    omega

set_option maxHeartbeats 6000000 in
theorem cubes (x : View) (all : ∀ t r, r < 2^(Verifier.Sets.rho v t) → At v x t r) :
    Cubes (params v) x := by
  constructor
  · intro r hr j hj
    have h := all .rd (256*r+j) (by cases v <;> change _ < 2048 <;> omega)
    cases v <;> exact h
  · intro i hi j hj
    have h := all .zd (256*i+j) (by cases v <;> change _ < 2048 <;> omega)
    cases v <;> exact h
  · intro s hs u hu
    have h := all .xa (512*s+u) (by
      cases v
      · change s < 32 at hs
        change _ < 16384
        omega
      · change s < 64 at hs
        change _ < 32768
        omega)
    cases v <;> exact h
  · intro u hu
    have h := all .sc u (by cases v <;> exact hu)
    cases v <;> exact h
  · intro r hr k
    have h := all .sb (256*r+k.val) (by cases v <;> change _ < 16384 <;> omega)
    unfold At at h
    rw [sb_column,sb_public] at h
    exact h
  · intro s
    have h := all .hd s.val (by cases v <;> exact s.isLt)
    unfold At at h
    rw [hd_column] at h
    cases v <;> exact h
  · have h := all .he 0 (by cases v <;> decide)
    cases v <;> exact h

end MldsaGkr.Proof.Protocol.Physical.Row
