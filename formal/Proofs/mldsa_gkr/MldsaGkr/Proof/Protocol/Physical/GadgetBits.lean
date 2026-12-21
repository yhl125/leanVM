import MldsaGkr.Proof.Protocol.GadgetBits
import MldsaGkr.Proof.Protocol.Physical.PhysicalInputs

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open Verifier.Sets (params retained base outputBase quotientBase auxBase Kind)
open MldsaGkr.Bridge.Sets (View position Stack bitAt pickSet)
open MldsaGkr.Reduction
open MldsaGkr.Lattice.Parametric (Member)
open FixedProjection (bitE)
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Linear
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace Family
variable (v : Variant)
variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] [Module E A] [Module E B]

def bfBits (bit : Nat → A) (one : A) (m s j b : Nat) : A :=
  if b = 0 then one
  else if b < 24 then oldBits v bit one m s (butterflyAddr s j 0) (b-1)
  else if b < 47 then oldBits v bit one m s (butterflyAddr s j 1) (b-24)
  else if b < 70 then bit (outputBase v m s (b-47) + butterflyAddr s j 0)
  else if b < 93 then bit (outputBase v m s (b-70) + butterflyAddr s j 1)
  else if b < 119 then bit (auxBase v m s (b-93) + j)
  else 0

def pwBits (bit : Nat → A) (one : A) (r f b : Nat) : A :=
  let a := params v
  if b = 0 then one
  else if b < 70+46*a.l then
    if r ≥ a.k then 0
    else if b < 1+23*a.l then bit (retained v .ah (256*(r*a.l+(b-1)/23)+f) ((b-1)%23))
    else if b < 1+46*a.l then bit (outputBase v ((b-(1+23*a.l))/23) 7 ((b-(1+23*a.l))%23)+f)
    else if b < 24+46*a.l then bit (outputBase v (a.l+2*a.k) 7 (b-(1+46*a.l))+f)
    else if b < 47+46*a.l then bit (outputBase v (a.l+a.k+r) 7 (b-(24+46*a.l))+f)
    else bit (outputBase v (a.l+r) 7 (b-(47+46*a.l))+f)
  else if b < 96+46*a.l then bit (quotientBase v (b-(70+46*a.l))+256*r+f)
  else 0

theorem map_bf (M : A →ₗ[E] B) (bit : Nat → A) (one : A) (m h j b : Nat) :
    M (bfBits v bit one m h j b) = bfBits v (fun i => M (bit i)) (M one) m h j b := by
  simp only [bfBits,apply_ite M,map_zero,map_old]

theorem map_pw (M : A →ₗ[E] B) (bit : Nat → A) (one : A) (r f b : Nat) :
    M (pwBits v bit one r f b) = pwBits v (fun i => M (bit i)) (M one) r f b := by
  simp only [pwBits,apply_ite M,map_zero]

theorem bf_bits_read (x : View) (m : Member (params v)) (s : Fin 8) (j : Fin 128) (b : Nat) :
    bfBits v (read x) 1 m s j b = bitE (Bridge.Sets.bf (params v) x m s j b) := by
  have l := butterfly_addr s j false
  have r := butterfly_addr s j true
  simp only [Bool.toNat_false] at l
  simp only [Bool.toNat_true] at r
  simp only [bfBits,Bridge.Sets.bf,l,r]
  split
  · rfl
  split
  · exact old_physical v x m s _ _ (by omega)
  split
  · exact old_physical v x m s _ _ (by omega)
  split
  · delta Bridge.Sets.stageBit
    rw [stage_at,ite_eq_right (by simp),Fin.val_succ,Nat.add_sub_cancel]
  split
  · delta Bridge.Sets.stageBit
    rw [stage_at,ite_eq_right (by simp),Fin.val_succ,Nat.add_sub_cancel]
  split
  · cases v <;> rfl
  · rfl

theorem quotient_at (x : View) (r f b : Nat) :
    read x (quotientBase v b+256*r+f) = bitE (Bridge.Sets.quotient (params v) x (f+256*r) b) := by
  rw [Nat.add_assoc,Nat.add_comm (256*r)]
  cases v <;> rfl

theorem matrix_at (x : View) (r k f b : Nat) :
    read x (retained v .ah (256*(r*(params v).l+k)+f) b) =
      bitE (Bridge.Sets.ah (params v) x (f+256*((params v).l*r+k)) b) := by
  rw [Nat.mul_comm r,Nat.add_comm _ f]
  cases v <;> rfl

theorem pw_bits_read (x : View) (a : Fin 2048) (b : Nat) :
    pwBits v (read x) 1 (a.val/256) (a.val%256) b =
      bitE (Reduction.Sets.pointwiseRow (params v) x a b) := by
  rw [Reduction.Sets.pointwiseRow]
  by_cases h : a.val/256 < (params v).k
  · rw [dite_eq_left h]
    simp only [pwBits,not_le.mpr h,ite_false,Bridge.Sets.pw]
    delta Bridge.Sets.stageBit
    by_cases z : b = 0
    · simp [z]
    simp only [z,ite_false]
    split_ifs <;> try omega
    all_goals simp only [stage_at,matrix_at,quotient_at,
      FixedProjection.bitE_false,show (8 : Fin 9).val - 1 = 7 by rfl,
      Lattice.Parametric.z,Lattice.Parametric.c,Lattice.Parametric.t,Lattice.Parametric.w,
      Lattice.Parametric.row,Fin.val_last]
  · rw [dite_eq_right h]
    simp only [pwBits,le_of_not_gt h,ite_true,Rows.Parametric.zeroProduct]
    split
    · rfl
    split
    · rw [ite_eq_right (by omega : ¬70+46*(params v).l ≤ b)]
      rfl
    rw [ite_eq_left (by omega : 70+46*(params v).l ≤ b)]
    split
    · rw [quotient_at,MLDSA.Lemmas.ZEncoding.bitValue_testBit _ _ _ (by omega),
        Nat.mod_add_div]
    · rw [Nat.testBit_lt_two_pow ((MLDSA.Lemmas.ZEncoding.bitValue_lt ..).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega)))]
      rfl

end Family
end
end MldsaGkr.Proof.Protocol.Physical
