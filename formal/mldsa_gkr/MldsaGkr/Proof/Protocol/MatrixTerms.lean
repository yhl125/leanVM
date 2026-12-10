import MldsaGkr.Proof.Protocol.LinearEntry
import MldsaGkr.Proof.Protocol.NativeSums
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

private def termBlocks :=
  List.ofFn ThetaTerm.wiring ++ List.ofFn ThetaTerm.outLane ++ [.middle] ++ List.ofFn ThetaTerm.opening ++
    (List.ofFn (fun f : Fin 3 => List.ofFn (ThetaTerm.stage f))).flatten ++ [.pwClaim]
private theorem blocks_cover : List.ofFn termAt = termBlocks := by decide +kernel

theorem sum_blocks (F : ThetaTerm → E) :
    (∑ j : Fin termCount, F (termAt j)) =
      (∑ s, F (.wiring s)) + (∑ l, F (.outLane l)) + F .middle + (∑ j, F (.opening j)) +
      (∑ f, ∑ t, F (.stage f t)) + F .pwClaim := by
  have eq := congrArg (fun ts : List ThetaTerm => (ts.map F).sum) blocks_cover
  simpa only [termBlocks,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,add_zero,List.map_ofFn,List.sum_ofFn,List.map_flatten,List.sum_flatten,Function.comp_def] using eq

theorem wire_blocks {p} (M : SparseRow E p →ₗ[E] E) (rows : Claims (SparseRow E p) p)
    (draw : Fin (drawDim p) → E) (a : Nat → E) :
    (∑ s : Fin 19, a s * M (termRow rows draw (.wiring s))) =
      (flatSchedules.map fun (f,k,_) => a k * M (foldRows (local_le f) draw (familyRow f))).sum +
        a 17 * M (termRow rows draw (.wiring 17)) + a 18 * M (termRow rows draw (.wiring 18)) := by
  let W := fun (j : Fin 19) => a j * M (termRow rows draw (.wiring j))
  have slots : (List.ofFn id : List (Fin 19)) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  have zero (j : Fin 19) (l : 1 ≤ j.val) (r : j.val ≤ 6) : W j = 0 := by
    simp [W,termRow,(reserved_slots_empty j l r).2]
  have leaf (f : MldsaGkr.Bridge.ConstraintWiring.Family) :
      W (pinSlot f) = a (pinSlot f).val * M (foldRows (local_le f) draw (familyRow f)) := by
    simp [W,termRow,wiring_slot_family.1]
  have pull : ((List.ofFn id : List (Fin 19)).map W).sum = ∑ j, W j := by rw [List.map_ofFn,List.sum_ofFn]; rfl
  change (∑ j, W j) = _
  rw [←pull,slots]
  simp only [flatSchedules,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp only [zero 1 (by decide) (by decide),zero 2 (by decide) (by decide),zero 3 (by decide) (by decide),
    zero 4 (by decide) (by decide),zero 5 (by decide) (by decide),zero 6 (by decide) (by decide),zero_add]
  change W (pinSlot .responseBits) + (W (pinSlot .highBits) + (W (pinSlot .matrixCandidate) + (W (pinSlot .matrixCounter) +
    (W (pinSlot .challengeByte) + (W (pinSlot .challengeCounter) + (W (pinSlot .signBit) + (W (pinSlot .challengeRecurrence) +
    (W (pinSlot .hintIndex) + (W (pinSlot .hintEndpoint) + (W (pinSlot .messagePrefix) + (W 17 + W 18))))))))))) = _
  simp only [leaf,add_assoc]
  rfl

def thetaArray (t : E) := (powers t Data.thetaExponents.length).toArray
theorem theta_get (t : E) (i : Fin termCount) : (thetaArray t).getD i.val 0 = t^i.val := by
  have fit : i.val<Data.thetaExponents.length := i.isLt
  simpa only [thetaArray,Array.getD_eq_getD_getElem?,List.getElem?_toArray,←List.getD_eq_getElem?_getD] using
    powers_getD t fit

def rawSum {p} (rows : Claims (SparseRow E p) p) (draw : Fin (drawDim p) → E)
    (M : SparseRow E p →ₗ[E] E) (th : Array E) (t : ThetaTerm) :=
  th.getD t.exponent.val 0 * M (termRow rows draw t)

theorem matrix_terms {p} (rows : Claims (SparseRow E p) p) (draw : Fin (drawDim p) → E)
    (M : SparseRow E p →ₗ[E] E) (t : E) :
    M (combined rows draw t) = ∑ j : Fin termCount, rawSum rows draw M (thetaArray t) (termAt j) := by
  simp only [combined,map_sum,map_smul,smul_eq_mul,rawSum,exponent_termAt,theta_get]

end
end MldsaGkr.Proof.Protocol

