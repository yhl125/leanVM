import MldsaGkr.Proof.Protocol.StageFold
import MldsaGkr.Proof.Protocol.Physical.StageRows
import MldsaGkr.Proof.Protocol.Physical.LinearEval

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

open Profiles (Variant)
open Verifier.Sets (Kind)
open Linear
namespace Family
variable (V : Variant)

def slotEval (f : Kind) (c : GadgetClaim) (one : E) (bit : Nat → E) (m s : Nat) :=
  ∑ j : Fin (f.inputs V), c.weights.getD j 0 * localForm V bit one f m s j

/-- Evaluating a gadget row sums its physical position kernel before the stage-specific taps. -/
theorem eval_family {h} (rhs : Bool) (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = 4+h) (hw : wd.length=17)
    (f : Kind) (c : GadgetClaim) (v : E) (t : Nat) (hc : h ≤ c.point.length) (hm : c.mu.length = 16) :
    evalSide rhs x (familyRowAt V (4+h) f c v t) = (if rhs then v else 0) +
      ∑ m : Fin (2^f.extra), ∑ s : SelectionHandoff.Slot, gadgetLocal (4+h) f c t m s *
        (stagePositionValue rhs (4+h) c y * slotEval V f c (if rhs then 1 else 0) (localBit rhs z wd) m s) := by
  let p := 4+h
  let M := evalSide rhs x
  let w := fun (i : Fin (2^p)) => localWeight rhs y i
  let one : E := if rhs then 1 else 0
  let bit := localBit rhs z wd
  have h1 (i : Fin (2^p)) : M (Pi.single none (1:E)) = w i * one := by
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
  have lin : M (localForm V (cellRow i) (constantRow (1:E)) f m s j) =
      w i * localForm V bit one f m s j := by
    rw [map_local,show M (constantRow (1:E)) = w i * one from h1 i]
    have cell (b : Nat) : M (cellRow i b) = w i * bit b := eval_cell x z y wd split hz hy hw rhs i b
    simp only [cell]
    exact (map_local V (LinearMap.mul E E (w i)) bit one f m s j).symm
  rw [map_smul,smul_eq_mul,lin]
  dsimp only [w,one,bit]
  ring
end Family
end
end MldsaGkr.Proof.Protocol.Physical
