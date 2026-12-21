import MldsaGkr.Proof.Protocol.SlotValues
import MldsaGkr.Proof.Protocol.Physical.SlotOrder

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
open Profiles (Variant)
open Verifier.Sets (params retained outputBase quotientBase auxBase Kind boundaryStart)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Family
variable (V : Variant)

def bfAt (c : GadgetClaim) (one : E) (bit : Nat → E) (pi st j : Nat) :=
  ∑ side ∈ range 2, ((∑ b ∈ range 23,
    (claimW c (1+23*side+b) * oldBits V bit one pi st (butterflyAddr st j side) b +
    claimW c (1+23*(side+2)+b) * bit (outputBase V pi st b+butterflyAddr st j side))) +
    if side=0 then ∑ b ∈ range 26, claimW c (93+b)*bit (auxBase V pi st b+j) else 0)


def pwWord (c : GadgetClaim) (bit : Nat → E) (r j b : Nat) :=
  let a := params V
  (∑ k ∈ range a.l, claimW c (1+23*k+b) * bit (retained V .ah (256*(r*a.l+k)+j) b)) +
  (∑ k ∈ range a.l, claimW c (1+23*(a.l+k)+b) * bit (outputBase V k 7 b+j)) +
  (claimW c (1+23*(2*a.l)+b)*bit (outputBase V (a.l+2*a.k) 7 b+j) +
    (claimW c (1+23*(2*a.l+1)+b)*bit (outputBase V (a.l+a.k+r) 7 b+j) +
      claimW c (1+23*(2*a.l+2)+b)*bit (outputBase V (a.l+r) 7 b+j)))

def pwAt (c : GadgetClaim) (bit : Nat → E) (r j : Nat) :=
  (if r < (params V).k then ∑ b ∈ range 23, pwWord V c bit r j b else 0) +
    ∑ b ∈ range 26, claimW c (70+46*(params V).l+b)*bit (quotientBase V b+256*r+j)

theorem bf_slot_eval (f : Kind) (bf : f.family ≠ .pw) (c : GadgetClaim) (one : E)
    (bit : Nat → E) (m s : Nat) :
    slotEval V f c one bit m s = claimW c 0 * one +
      ((members V f)[m]?.map (fun pi => bfAt V c one bit pi (s/128) (s%128))).getD 0 := by
  have width : f.inputs V = 119 := by cases f <;> first | rfl | exact False.elim (bf rfl)
  let val := fun idx => claimW c idx * localForm V bit one f m s idx
  unfold slotEval
  simp_rw [←claimW_eq]
  change (∑ i : Fin (f.inputs V), val i.val) = _
  rw [width]
  cases hit : (members V f)[m]? with
  | none =>
    have e : val = fun j => if j = 0 then claimW c 0 * one else 0 := by
      funext j
      simp only [val,localForm,bf,ite_false,hit]
      split <;> simp_all only [mul_zero]
    simp [e]
  | some pi =>
    let F := fun idx => claimW c idx * bfBits V bit one pi (s/128) (s%128) idx
    have e : val = F := by funext i; simp only [val,F,localForm,bf,ite_false,hit]
    rw [e,bf_order_sum]
    have zero : F 0 = claimW c 0 * one := by simp [F,bfBits]
    rw [zero]
    apply congrArg (claimW c 0 * one + ·)
    change bfLocalSum F = bfAt V c one bit pi (s/128) (s%128)
    unfold bfLocalSum bfAt
    apply sum_congr rfl
    intro side hs
    have hs' := mem_range.mp hs
    apply congrArg₂ (·+·)
    · apply sum_congr rfl
      intro b hb
      have hb' := mem_range.mp hb
      interval_cases side <;>
        simp (disch := omega) only [F,bfBits,ite_eq_left,ite_eq_right] <;>
        simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_sub_cancel_left]
    · split_ifs
      · apply sum_congr rfl
        intro b hb
        have hb' := mem_range.mp hb
        simp (disch := omega) only [F,bfBits,ite_eq_left,ite_eq_right]
        simp only [Nat.add_sub_cancel_left]
      · rfl

theorem pw_slot_eval (c : GadgetClaim) (one : E) (bit : Nat → E) (m s : Nat) :
    slotEval V .pointwise c one bit m s = claimW c 0 * one +
      pwAt V c bit ((1024*m+s)/256) ((1024*m+s)%256) := by
  let r := (1024*m+s)/256
  let j := (1024*m+s)%256
  let F := fun idx => claimW c idx * pwBits V bit one r j idx
  unfold slotEval
  simp_rw [←claimW_eq]
  change (∑ i : Fin (Kind.inputs V .pointwise), F i.val) = _
  rw [pw_order_sum,show F 0 = claimW c 0 * one by simp [F,pwBits]]
  apply congrArg (claimW c 0 * one + ·)
  unfold pwLocalSum pwAt
  dsimp only
  apply congrArg₂ (·+·)
  · rw [show (if (1024*m+s)/256 < (params V).k then ∑ b ∈ range 23, pwWord V c bit ((1024*m+s)/256) ((1024*m+s)%256) b else 0) =
        ∑ b ∈ range 23, if r < (params V).k then pwWord V c bit r j b else 0 by
      by_cases z : (1024*m+s)/256 < (params V).k <;> simp [r,j,z]]
    apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    change _ = if r < (params V).k then pwWord V c bit r j b else 0
    split
    · rename_i live
      unfold pwWord
      dsimp only
      apply congrArg₂ (·+·)
      · rw [←sum_add_distrib]
        apply sum_congr rfl
        intro k hk
        have hk' := mem_range.mp hk
        simp (disch := omega) only [F,pwBits,ite_eq_left,ite_eq_right]
        rw [show 1+23*k+b-1 = 23*k+b by omega,
          show 1+23*((params V).l+k)+b-(1+23*(params V).l) = 23*k+b by omega,
          show (23*k+b)/23 = k by omega, show (23*k+b)%23 = b by omega]
      · simp (disch := omega) only [F,pwBits,ite_eq_left,ite_eq_right]
        rw [show 1+23*(2*(params V).l)+b-(1+46*(params V).l) = b by omega,
          show 1+23*(2*(params V).l+1)+b-(24+46*(params V).l) = b by omega,
          show 1+23*(2*(params V).l+2)+b-(47+46*(params V).l) = b by omega]
    · rename_i pad
      simp (disch := omega) only [F,pwBits,ite_eq_left,ite_eq_right,mul_zero,add_zero]
      apply sum_eq_zero
      intro k hk
      have hk' := mem_range.mp hk
      simp (disch := omega) only [ite_eq_left,mul_zero,add_zero]
  · apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    simp (disch := omega) only [F,pwBits,ite_eq_left,ite_eq_right,Nat.add_sub_cancel_left,r,j]

theorem slot_scale (f : Kind) (c : GadgetClaim) (v one : E) (bit : Nat → E) (m s : Nat) :
    v * slotEval V f c one bit m s = slotEval V f c (v*one) (fun a => v*bit a) m s := by
  simp only [slotEval,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_left_comm]
  exact congrArg (c.weights.getD b.val 0 * ·) (map_local V (LinearMap.mul E E v) bit one f m s b)

end Family
end
end MldsaGkr.Proof.Protocol.Physical
