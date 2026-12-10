import MldsaGkr.Proof.Protocol.SlotOrder
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open MldsaGkr.Bridge MldsaGkr.Bridge.PhysicalGadgets MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxHeartbeats 1800000

def claimW (c : GadgetClaim) (idx : Nat) := c.weights.toArray.getD idx 0
theorem claimW_eq (c : GadgetClaim) (idx : Nat) : claimW c idx = c.weights.getD idx 0 := by
  simp [claimW,Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]

def bfAt (c : GadgetClaim) (one : E) (bit : Nat → E) (pi st j : Nat) :=
  ∑ side ∈ range 2, ((∑ b ∈ range 23,
    (claimW c (1+23*side+b) * formEvalAt one bit (oldBits pi st (butterflyAddr st j side) b) +
    claimW c (1+23*(side+2)+b) * bit (outputBase pi st b+butterflyAddr st j side))) +
    if side=0 then ∑ b ∈ range 26, claimW c (93+b)*bit (auxBase pi st b+j) else 0)

def pwAt (c : GadgetClaim) (bit : Nat → E) (r j : Nat) :=
  (∑ b ∈ range 23, ((∑ k ∈ range 4, (claimW c (1+23*k+b) * bit (columnOffset .ah (256*(4*r+k)+j) b) +
    claimW c (1+23*(4+k)+b) * bit (outputBase k 7 b+j))) +
    ([(8,12),(9,8+r),(10,4+r)].map (fun (k,pi) => claimW c (1+23*k+b)*bit (outputBase pi 7 b+j))).sum)) +
    ∑ b ∈ range 26, claimW c (254+b)*bit (quotientBase b+256*r+j)

private theorem tap_eval (one : E) (bit : Nat → E) (a : Nat) : formEvalAt one bit (tap a) = bit a := by
  simp [formEvalAt,tap]

private theorem bf_coeff (f : TerminalDraw.Family) (bf : f ≠ .pw) (c : GadgetClaim) (one : E)
    (bit : Nat → E) (m s : Nat) (idx : Nat) :
    c.weights.getD idx 0 * formEvalAt one bit (localForm f m s idx) =
      claimW c idx * formEvalAt one bit (bfBits (member (bfIndex f) m) (s/128) (s%128) idx) := by
  cases f <;> first | contradiction | simp only [localForm,claimW_eq]

theorem bf_slot_eval (f : TerminalDraw.Family) (bf : f ≠ .pw) (c : GadgetClaim) (one : E)
    (bit : Nat → E) (m s : Nat) :
    slotEval f c one bit m s = claimW c 0 * one + bfAt c one bit (member (bfIndex f) m) (s/128) (s%128) := by
  let pi := (member (bfIndex f) m).val
  let F := fun idx => claimW c idx * formEvalAt one bit (bfBits pi (s/128) (s%128) idx)
  have width : inputWidth f = 119 := by cases f <;> first | rfl | contradiction
  unfold slotEval
  simp_rw [bf_coeff f bf]
  change (∑ i : Fin (inputWidth f), F i.val) = _
  rw [width,bf_order_sum]
  have zero : F 0 = claimW c 0 * one := by simp [F,bfBits,formEvalAt]
  rw [zero]
  apply congrArg (claimW c 0 * one + ·)
  unfold bfLocalSum bfAt
  apply sum_congr rfl
  intro side hs
  have hs' := mem_range.mp hs
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    interval_cases side <;>
      simp (disch := omega) only [F,bfBits,ite_eq_left,ite_eq_right,tap_eval] <;>
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.add_sub_cancel_left,pi]
  · split_ifs
    · apply sum_congr rfl
      intro b hb
      have hb' := mem_range.mp hb
      simp (disch := omega) only [F,bfBits,ite_eq_left,ite_eq_right,tap_eval]
      simp only [Nat.add_sub_cancel_left,pi]
    · rfl

theorem pw_slot_eval (c : GadgetClaim) (one : E) (bit : Nat → E) (m s : Nat) :
    slotEval .pw c one bit m s = claimW c 0 * one + pwAt c bit (s/256) (s%256) := by
  let r := s/256
  let j := s%256
  let F := fun idx => claimW c idx * formEvalAt one bit (pwBits r j idx)
  change (∑ i : Fin 280, c.weights.getD i.val 0 * formEvalAt one bit (pwBits r j i.val)) = _
  simp_rw [←claimW_eq]
  change (∑ i : Fin 280, F i.val) = _
  rw [pw_order_sum]
  have zero : F 0 = claimW c 0 * one := by simp [F,pwBits,formEvalAt]
  rw [zero]
  apply congrArg (claimW c 0 * one + ·)
  unfold pwLocalSum pwAt
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    apply congrArg₂ (·+·)
    · apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      simp (disch := omega) only [F,pwBits,ite_eq_left,ite_eq_right,tap_eval]
      rw [show 1+23*k+b-1 = 23*k+b by omega, show 1+23*(4+k)+b-93 = 23*k+b by omega,
        show (23*k+b)/23 = k by omega, show (23*k+b)%23 = b by omega]
    · simp (disch := omega) only [F,pwBits,ite_eq_left,ite_eq_right,tap_eval,
        List.map_cons,List.map_nil,
        List.sum_cons,List.sum_nil,add_zero]
      simp only [Nat.reduceMul,Nat.reduceAdd,Nat.add_sub_cancel_left,r,j]
  · apply sum_congr rfl
    intro b hb
    have hb' := mem_range.mp hb
    simp (disch := omega) only [F,pwBits,ite_eq_left,ite_eq_right,tap_eval]
    simp only [Nat.add_sub_cancel_left,r,j]

theorem slot_scale (f : TerminalDraw.Family) (c : GadgetClaim) (v one : E) (bit : Nat → E) (m s : Nat) :
    v * slotEval f c one bit m s = slotEval f c (v*one) (fun a => v*bit a) m s := by
  simp only [slotEval,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [mul_left_comm]
  apply congrArg (c.weights.getD b.val 0 * ·)
  simp only [formEvalAt,List.sum_map_mul_left,mul_add]
  split <;> simp

end
end MldsaGkr.Proof.Protocol

