import MldsaGkr.Proof.Protocol.StageFold
import MldsaGkr.Proof.Protocol.NativeSums
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def bfOrder : List Nat := 0 :: (List.range 2).flatMap fun side =>
  ((List.range 23).flatMap fun b => [1+23*side+b,1+23*(side+2)+b]) ++
    (if side=0 then (List.range 26).map (93+·) else [])
def pwOrder : List Nat := 0 :: ((List.range 23).flatMap (fun b =>
  ((List.range 4).flatMap fun k => [1+23*k+b,1+23*(4+k)+b]) ++ [1+23*8+b,1+23*9+b,1+23*10+b])) ++
  (List.range 26).map (254+·)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem allocated : bfOrder.Perm (List.range 119) ∧ pwOrder.Perm (List.range 280) := by decide +kernel

def bfLocalSum (F : Nat → E) :=
  ∑ side ∈ range 2, ((∑ b ∈ range 23, (F (1+23*side+b) + F (1+23*(side+2)+b))) +
    if side=0 then ∑ b ∈ range 26, F (93+b) else 0)
def pwLocalSum (F : Nat → E) :=
  (∑ b ∈ range 23, ((∑ k ∈ range 4, (F (1+23*k+b) + F (1+23*(4+k)+b))) +
    (F (1+23*8+b) + (F (1+23*9+b) + F (1+23*10+b))))) + ∑ b ∈ range 26, F (254+b)

theorem bf_order_sum (F : Nat → E) : (∑ j : Fin 119, F j.val) = F 0 + bfLocalSum F := by
  rw [Fin.sum_univ_eq_sum_range F,←range_values,←(allocated.1.map F).sum_eq]
  simp only [bfOrder,List.map_cons,List.sum_cons,List.map_flatMap,List.sum_flatMap,List.map_append,
    List.sum_append,List.map_nil,List.sum_nil,add_zero,range_values]
  apply congrArg (F 0 + ·)
  unfold bfLocalSum
  apply sum_congr rfl
  intro side _
  split_ifs <;> simp [range_values,List.map_map,Function.comp_def]

theorem pw_order_sum (F : Nat → E) : (∑ j : Fin 280, F j.val) = F 0 + pwLocalSum F := by
  rw [Fin.sum_univ_eq_sum_range F,←range_values,←(allocated.2.map F).sum_eq]
  simp only [pwOrder,List.map_cons,List.sum_cons,List.map_flatMap,List.sum_flatMap,List.map_append,
    List.sum_append,List.map_nil,List.sum_nil,add_zero,List.map_map,Function.comp_def,range_values,pwLocalSum]
  abel

end
end MldsaGkr.Proof.Protocol

