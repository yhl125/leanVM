import MldsaGkr.Proof.Protocol.PhysicalInputs
import MldsaGkr.Proof.Protocol.Physical.LinearRead
import MldsaGkr.Proof.Protocol.Physical.LinearPins
import MldsaGkr.Proof.Protocol.Physical.StageTargets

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

def oldBits (bit : Nat → A) (one : A) (m h r b : Nat) : A :=
  let a := params v
  let read := LocalWiring.form v bit one
  if h > 0 then bit (outputBase v m (h-1) b+r)
  else if m < a.l then read .zd (256*m+r) "zc" b
  else if m < a.l+a.k then read .rd (256*(m-a.l)+r) "r" b
  else if m < a.l+2*a.k then
    if b < 13 then 0 else bit (base v 13+256+10*((m-a.l-a.k)*256+r)+b-13)
  else if b == 0 || b ≥ 13 then read .sb (256*a.τ+r) "cur" (if b ≥ 13 then 1 else 0)
  else 0

theorem map_old (M : A →ₗ[E] B) (bit : Nat → A) (one : A) (m h r b : Nat) :
    M (oldBits v bit one m h r b) = oldBits v (fun j => M (bit j)) (M one) m h r b := by
  simp only [oldBits,apply_ite M,map_zero,LocalWiring.map_form]

def read (x : View) (j : Nat) : E := bitE (bitAt x j)

theorem stage_at (x : View) (m h j b : Nat) :
    read x (outputBase v m h b+j) = bitE (Bridge.Sets.stage (params v) x m h j b) := by
  cases v <;> rfl

theorem old_physical (x : View) (m : Member (params v)) (h : Fin 8) (r : Fin 256) (b : Nat)
    (hb : b < 23) :
    oldBits v (read x) 1 m.val h.val r.val b =
      bitE (Bridge.Sets.stageBit (params v) x m h.castSucc r b) := by
  delta Bridge.Sets.stageBit
  simp only [oldBits,Fin.val_castSucc]
  by_cases hh : h.val = 0
  · rw [ite_eq_left hh,ite_eq_right (by omega : ¬h.val > 0),Bridge.Sets.startBit]
    simp only [LocalWiring.form_eq]
    split
    · change LocalWiring.scalar v x .zd _ "zc" b = _
      rw [LocalWiring.scalar_eq v x (w:=23) (by cases v <;> decide) _ _ hb,LocalWiring.zd_zc,LocalWiring.value_bit]
    · split
      · change LocalWiring.scalar v x .rd _ "r" b = _
        rw [LocalWiring.scalar_eq v x (w:=23) (by cases v <;> decide) _ _ hb,LocalWiring.rd_r,
          LocalWiring.wires_at _ _ _ _ hb,Nat.zero_add]
      · split
        · split
          · rfl
          · rw [LocalWiring.key v x _ _ _ (by omega) r.isLt (by omega),read,
              Nat.sub_sub,Nat.mul_comm _ 256,Nat.add_sub_assoc (by omega : 13 ≤ b)]
        · delta Bridge.Sets.signed Rows.Parametric.signedBits
          by_cases lo : b = 0
          · subst b
            simp only [beq_self_eq_true,Bool.true_or,ite_true,show ¬(0:Nat) ≥ 13 by decide,ite_false]
            change LocalWiring.scalar v x .sb _ "cur" 0 = _
            rw [LocalWiring.scalar_eq v x (w:=2) (by cases v <;> decide) _ _ (by decide),LocalWiring.sb_cur]
            rfl
          by_cases hi : b ≥ 13
          · simp [hi,lo]
            change LocalWiring.scalar v x .sb _ "cur" 1 = _
            rw [LocalWiring.scalar_eq v x (w:=2) (by cases v <;> decide) _ _ (by decide),LocalWiring.sb_cur]
            rfl
          · simp [lo,hi]
  · rw [ite_eq_right hh,ite_eq_left (by omega : h.val > 0),stage_at]

end Family
end
end MldsaGkr.Proof.Protocol.Physical
