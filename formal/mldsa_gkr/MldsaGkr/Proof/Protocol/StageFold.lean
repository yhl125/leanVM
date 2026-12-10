import MldsaGkr.Proof.Protocol.StageRows
import MldsaGkr.Proof.Protocol.LinearEval
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def stagePositionValue (rhs : Bool) (p : Nat) (c : GadgetClaim) (y : List E) :=
  if rhs then sumE c.mu else
    eqEval (c.point.take (p-4)) (y.drop 4) * dot (eqKernel (y.take 4)) c.mu

theorem position_sum {h} (rhs : Bool) (c : GadgetClaim) (y : List E) (hy : y.length = 4+h)
    (hc : h ≤ c.point.length) (hm : c.mu.length = 16) :
    (∑ i : Fin (2^(4+h)), gadgetPosition (4+h) c i * localWeight rhs y i) =
      stagePositionValue rhs (4+h) c y := by
  let a := c.point.take h
  let lo := y.take 4
  let hi := y.drop 4
  have al : a.length = h := by simp [a,hc]
  have ll : lo.length = 4 := by simp [lo,hy]
  have hl : hi.length = h := by simp [hi,hy]
  have weight (i : Lane) (s : Bits h) : gadgetPosition (4+h) c (positionIndex h (i,s)) =
      eqAt a (address h s) * c.mu.getD i.val 0 := by
    simp only [gadgetPosition,position_index,show 4+h-4=h by lia,Nat.add_mul_div_left _ _ (by decide : 0<16),
      Nat.div_eq_of_lt i.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,a]
  have tap (i : Lane) (s : Bits h) : kernelTap y (positionIndex h (i,s)) = eqAt lo i * eqAt hi (address h s) := by
    rw [kernelTap_eq,hy,ite_eq_left (positionIndex h (i,s)).isLt,position_index]
    have eq := eqAt_append_split lo hi (l := i.val) (by rw [ll]; exact i.isLt) (address h s)
    rw [ll] at eq
    exact (show lo++hi = y from List.take_append_drop ..) ▸ eq
  rw [←(positionIndex h).sum_comp,Fintype.sum_prod_type,sum_comm,stagePositionValue,show 4+h-4=h by lia]
  cases rhs with
  | true =>
    have aTotal : (∑ s : Bits h, eqAt a (address h s)) = 1 := by
      rw [(address h).sum_comp (fun i => eqAt a i),Fin.sum_univ_eq_sum_range (eqAt a) (2^h)]
      simpa only [al] using sum_eqAt a
    have muTotal : (∑ i : Lane, c.mu.getD i.val 0) = sumE c.mu := by
      rw [LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,←List.sum_ofFn,ofFn_getD hm]
    simp only [weight,localWeight,ite_true,mul_one,←mul_sum,←sum_mul,aTotal,one_mul,muTotal]
  | false =>
    have eTotal : (∑ s : Bits h, eqAt a (address h s) * eqAt hi (address h s)) = eqEval a hi := by
      change (∑ s, (fun j : Fin (2^h) => eqAt a j * eqAt hi j) (address h s)) = _
      rw [(address h).sum_comp (fun j => eqAt a j * eqAt hi j),Fin.sum_univ_eq_sum_range (fun j => eqAt a j * eqAt hi j) (2^h)]
      simpa only [al] using multiply_kernels a hi (al.trans hl.symm)
    have dotTotal : (∑ i : Lane, eqAt lo i * c.mu.getD i.val 0) = dot (eqKernel lo) c.mu := by
      exact (dot_full lo c.mu (by simp [ll]) hm).symm
    simp only [localWeight,Bool.false_eq_true,ite_false,tap,weight]
    change _ = eqEval a hi * dot (eqKernel lo) c.mu
    rw [←eTotal,←dotTotal,sum_mul]
    apply sum_congr rfl
    intro s _
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring

def slotEval (f : TerminalDraw.Family) (c : GadgetClaim) (one : E) (bit : Nat → E) (m s : Nat) :=
  ∑ j : Fin (inputWidth f), c.weights.getD j 0 * formEvalAt one bit (localForm f m s j)

/-- Evaluating a gadget row sums its physical position kernel before the stage-specific taps. -/
theorem eval_family {h} (rhs : Bool) (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = 4+h) (hw : wd.length=16)
    (f : TerminalDraw.Family) (c : GadgetClaim) (v : E) (t : Nat) (hc : h ≤ c.point.length) (hm : c.mu.length = 16) :
    evalSide rhs x (familyRowAt (4+h) f c v t) = (if rhs then v else 0) +
      ∑ m : Fin (2^memberBits f), ∑ s : SelectionHandoff.Slot, gadgetLocal (4+h) f c t m s *
        (stagePositionValue rhs (4+h) c y * slotEval f c (if rhs then 1 else 0) (localBit rhs z wd) m s) := by
  let p := 4+h
  let M := evalSide rhs x
  let w := fun (i : Fin (2^p)) => localWeight rhs y i
  let one : E := if rhs then 1 else 0
  let bit := localBit rhs z wd
  have h1 (i : Fin (2^p)) : M (Pi.single none 1) = w i * one := by
    cases rhs <;> simp [M,w,one,eval_constant,localWeight]
  unfold familyRowAt
  rw [map_add,eval_constant,map_sum]
  apply congrArg ((if rhs then v else 0) + ·)
  apply sum_congr rfl
  intro m _
  rw [map_sum]
  apply sum_congr rfl
  intro s _
  rw [map_smul,smul_eq_mul,map_sum,←position_sum rhs c y hy hc hm,sum_mul]
  apply congrArg (gadgetLocal (4+h) f c t m s * ·)
  apply sum_congr rfl
  intro i _
  rw [map_smul,smul_eq_mul,map_sum,slotEval,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,form_linear (evalSide rhs x) i (w i) one bit
    (eval_cell x z y wd split hz hy hw rhs i) (h1 i)]
  dsimp only [w,one,bit]
  ring
end
end MldsaGkr.Proof.Protocol

