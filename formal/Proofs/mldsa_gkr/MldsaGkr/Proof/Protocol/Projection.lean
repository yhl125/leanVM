import MldsaGkr.Proof.Protocol.Scatter
import MldsaGkr.Proof.Protocol.GadgetMoves
import LeanVM.Protocol.Keccak.Rmfe

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open GadgetLayer FixedProjection Finset
noncomputable section

/-- The 47 coefficients are projected with exactly the masks in the fixed-layer move. -/
theorem gadget_projection (μ : FixedProjection.Lane → E) (m : Fin 47 → E) :
    sumE ((List.ofFn m).zipIdx.map fun (v,j) =>
      v * sumE (((List.ofFn μ).zip rmfeProject).filterMap fun (w,mask) =>
        if mask.testBit j then some w else none)) = wireProjection μ m := by
  rw [indexed, List.map_ofFn, LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum, List.sum_ofFn,
    wireProjection]
  apply sum_congr rfl
  intro j _
  dsimp only [Function.comp_apply]
  rw [mul_comm]
  apply congrArg (· * m j)
  have e : (fun (q : E × Nat) => match q with
        | (w,mask) => if mask.testBit j then some w else none) =
      (fun q => if q.2.testBit j then some q.1 else none) := by funext q; rfl
  rw [e, sumE_zip_filterMap (fun z => z.testBit j) _ _ (by simp [rmfeProject_length]),
    List.length_ofFn, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [rmfe_tables_eq.2,read_ofFn]

theorem gadget_laneWeights (s : E) : keccakInstanceWeights s = List.ofFn (FixedProjection.laneWeight s) := by
  apply List.ext_getElem
  · simp only [keccakInstanceWeights_length,List.length_ofFn]
  · intro i hi hj
    have h : i < 16 := by rwa [keccakInstanceWeights_length] at hi
    rw [←List.getD_eq_getElem _ 0 hi,keccakInstanceWeights_getD s h,List.getElem_ofFn,
      embP_eval, FixedProjection.laneWeight_eq, rmfe_tables_eq.1]

theorem gadget_kappa (s : E) : sumE (keccakInstanceWeights s) = kappa s := by
  rw [gadget_laneWeights,LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,List.sum_ofFn,kappa]

end
end MldsaGkr.Proof.Protocol

