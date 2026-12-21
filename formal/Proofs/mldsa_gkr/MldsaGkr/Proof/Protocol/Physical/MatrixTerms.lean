import MldsaGkr.Proof.Protocol.MatrixTerms
import MldsaGkr.Proof.Protocol.Physical.LinearEntry
import MldsaGkr.Proof.Protocol.Physical.NativeSums

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

open Profiles (Variant layout)
open Verifier.Sets (flatIds)
open Reduction.LinearConsistency (drawDim)
variable (V : Variant)

private def termBlocks : List (ThetaTerm V) :=
  List.ofFn ThetaTerm.wiring ++ List.ofFn ThetaTerm.outLane ++ [.middle] ++ List.ofFn ThetaTerm.opening ++
    (List.ofFn (fun f : Fin 3 => List.ofFn (ThetaTerm.stage f))).flatten ++ [.pwClaim]

private theorem blocks_cover :
    List.ofFn (termAt (V:=V)) = termBlocks V := by
  apply List.map_injective_iff.mpr (Function.LeftInverse.injective (termAt_exponent (V:=V)))
  cases V <;> decide +kernel

theorem sum_blocks (F : ThetaTerm V → E) :
    (∑ j : Fin (termCount V), F (termAt j)) =
      (∑ s, F (.wiring s)) + (∑ l, F (.outLane l)) + F .middle + (∑ j, F (.opening j)) +
      (∑ f, ∑ t, F (.stage f t)) + F .pwClaim := by
  have eq := congrArg (fun ts : List (ThetaTerm V) => (ts.map F).sum) (blocks_cover V)
  simpa only [termBlocks,List.map_append,List.sum_append,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,add_zero,List.map_ofFn,List.sum_ofFn,List.map_flatten,List.sum_flatten,Function.comp_def] using eq

def pinFold {p} (draw : Fin (drawDim p) → E) (id : Nat) : SparseRow E p :=
  if h : id ∈ flatIds then foldRows (dim_le V h) draw (familyRow V id) else 0

theorem wire_blocks {p} (M : SparseRow E p →ₗ[E] E) (rows : Claims V p)
    (draw : Fin (drawDim p) → E) (a : Nat → E) :
    (∑ s : Fin 19, a s * M (termRow rows draw (.wiring s))) =
      (flatIds.map fun k => a k * M (pinFold V draw k)).sum +
        a 17 * M (termRow rows draw (.wiring 17)) + a 18 * M (termRow rows draw (.wiring 18)) := by
  let W := fun (j : Fin 19) => a j * M (termRow rows draw (.wiring j))
  have slots : (List.ofFn id : List (Fin 19)) = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := by decide
  have zero (j : Fin 19) (l : 1 ≤ j.val) (r : j.val ≤ 6) : W j = 0 := by
    have off : j.val ∉ flatIds := by delta flatIds; simp; omega
    simp only [W,termRow,gather,off,dite_false,show j.val ≠ 17 by omega,
      show j.val ≠ 18 by omega,ite_false,id_eq,map_zero,mul_zero]
  have pull : ((List.ofFn id : List (Fin 19)).map W).sum = ∑ j, W j := by rw [List.map_ofFn,List.sum_ofFn]; rfl
  change (∑ j, W j) = _
  rw [←pull,slots]
  delta flatIds
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  simp only [zero 1 (by decide) (by decide),zero 2 (by decide) (by decide),zero 3 (by decide) (by decide),
    zero 4 (by decide) (by decide),zero 5 (by decide) (by decide),zero 6 (by decide) (by decide),zero_add,add_assoc]
  rfl

def thetaArray (t : E) := (powers t (Verifier.Sets.Data.thetaExponents V).length).toArray
theorem theta_get (t : E) (i : Fin (termCount V)) : (thetaArray V t).getD i.val 0 = t^i.val := by
  have fit : i.val < (Verifier.Sets.Data.thetaExponents V).length := by
    delta Verifier.Sets.Data.thetaExponents
    rw [List.length_range,←count_eq]
    exact i.isLt
  simpa only [thetaArray,Array.getD_eq_getD_getElem?,List.getElem?_toArray,←List.getD_eq_getElem?_getD] using
    powers_getD t fit

def rawSum {p} (rows : Claims V p) (draw : Fin (drawDim p) → E)
    (M : SparseRow E p →ₗ[E] E) (th : Array E) (t : ThetaTerm V) :=
  th.getD t.exponent.val 0 * M (termRow rows draw t)

theorem matrix_terms {p} (rows : Claims V p) (draw : Fin (drawDim p) → E)
    (M : SparseRow E p →ₗ[E] E) (t : E) :
    M (combined rows draw t) = ∑ j : Fin (termCount V), rawSum V rows draw M (thetaArray V t) (termAt j) := by
  simp only [combined,map_sum,map_smul,smul_eq_mul,rawSum,exponent_termAt,theta_get]

end
end MldsaGkr.Proof.Protocol.Physical
