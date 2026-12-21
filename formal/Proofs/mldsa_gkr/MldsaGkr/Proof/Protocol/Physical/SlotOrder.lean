import MldsaGkr.Proof.Protocol.SlotOrder
import MldsaGkr.Proof.Protocol.Physical.StageFold
import MldsaGkr.Proof.Protocol.Physical.NativeSums

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

open Profiles (Variant)
open Verifier.Sets (Kind params)
namespace Family
variable (v : Variant)

def pwOrder :=
  let l := (params v).l
  0 :: ((List.range 23).flatMap (fun b =>
    ((List.range l).flatMap fun k => [1+23*k+b,1+23*(l+k)+b]) ++
      [1+23*(2*l)+b,1+23*(2*l+1)+b,1+23*(2*l+2)+b])) ++
    (List.range 26).map (70+46*l+·)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem allocated : (pwOrder v).Perm (List.range (Kind.inputs v .pointwise)) := by
  cases v <;> decide +kernel

def pwLocalSum (F : Nat → E) :=
  let l := (params v).l
  (∑ b ∈ range 23, ((∑ k ∈ range l, (F (1+23*k+b) + F (1+23*(l+k)+b))) +
    (F (1+23*(2*l)+b) + (F (1+23*(2*l+1)+b) + F (1+23*(2*l+2)+b))))) +
      ∑ b ∈ range 26, F (70+46*l+b)

theorem pw_order_sum (F : Nat → E) :
    (∑ j : Fin (Kind.inputs v .pointwise), F j.val) = F 0 + pwLocalSum v F := by
  rw [Fin.sum_univ_eq_sum_range F,←range_values,←((allocated v).map F).sum_eq]
  simp only [pwOrder,List.map_cons,List.sum_cons,List.map_flatMap,List.sum_flatMap,List.map_append,
    List.sum_append,List.map_nil,List.sum_nil,add_zero,List.map_map,Function.comp_def,range_values,pwLocalSum]
  abel

end Family
end
end MldsaGkr.Proof.Protocol.Physical
