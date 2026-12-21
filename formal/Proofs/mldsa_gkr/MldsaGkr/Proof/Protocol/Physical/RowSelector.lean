import MldsaGkr.Proof.Protocol.Physical.RowPublic
import MldsaGkr.Proof.Protocol.Physical.LeafPoint
import MldsaGkr.Proof.Protocol.RowSelector

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable PointClaim)
open Verifier.Sets (rho sources rowLeaf tableData constraints)
open MldsaGkr.Reduction
open Reduction.RowConstraints (Item Wire Inputs)
open Bridge.Sets (Stack)
open Row
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open LeanVM.Protocol.EndToEnd.Front
noncomputable section
set_option maxRecDepth 20000
variable (v : Variant)

open LeanVM.Protocol.Ring

def rowPart {p} (t : ConstraintTable) (r : Fin (dim v p) → E) := List.ofFn (fun i => r (low v t i))
def posPart {p} (r : Fin (dim v p) → E) := List.ofFn (fun i : Fin p => r (i.natAdd (layout v).rowLog))

private theorem middle_ofFn {a m p} (x : Fin ((a+m)+p) → E) :
    ((List.ofFn x).take (a+m)).drop a = List.ofFn (fun i : Fin m => x ((i.natAdd a).castAdd p)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp only [List.getElem_drop,List.getElem_take,List.getElem_ofFn]
    rfl

private theorem split_selector {a m p} (τ x : Fin ((a+m)+p) → E) :
    (∏ i, if i.val < a ∨ a+m ≤ i.val then 1+τ i+x i else x i) =
      prodE (((List.ofFn x).take (a+m)).drop a) *
        eqEval (List.ofFn (fun j : Fin a => τ ((j.castAdd m).castAdd p)))
          (List.ofFn (fun j : Fin a => x ((j.castAdd m).castAdd p))) *
        eqEval (List.ofFn (fun j : Fin p => τ (j.natAdd (a+m))))
          (List.ofFn (fun j : Fin p => x (j.natAdd (a+m)))) := by
  rw [Fin.prod_univ_add,Fin.prod_univ_add,middle_ofFn,prodE_eq_prod,List.prod_ofFn,
    eqEval_ofFn,eqEval_ofFn]
  have mid (j : Fin m) : ¬(a+j.val < a ∨ a+m ≤ a+j.val) := by lia
  simp only [Fin.val_castAdd,Fin.val_natAdd,eqP,Fin.is_lt,true_or,or_true,
    ite_true,mid,ite_false,Nat.le_add_right]
  rw [mul_comm (∏ j : Fin a, _) (∏ j : Fin m, _)]

private theorem split_at {a h p} (le : a ≤ h) (τ x : Fin (h+p) → E) :
    (∏ i, if i.val < a ∨ h ≤ i.val then 1+τ i+x i else x i) =
      prodE (((List.ofFn x).take h).drop a) *
        eqEval (List.ofFn (fun j : Fin a => τ ((j.castLE le).castAdd p)))
          (List.ofFn (fun j : Fin a => x ((j.castLE le).castAdd p))) *
        eqEval (List.ofFn (fun j : Fin p => τ (j.natAdd h)))
          (List.ofFn (fun j : Fin p => x (j.natAdd h))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  exact split_selector (a := a) (m := m) τ x

set_option maxHeartbeats 800000 in
theorem selector_parts {p} (t : ConstraintTable) (τ x : Fin (dim v p) → E) :
    selector v t τ x = prodE (((List.ofFn x).take (layout v).rowLog).drop (rho v t)) *
      eqEval (rowPart v t τ) (rowPart v t x) * eqEval (posPart v τ) (posPart v x) := by
  refine Eq.trans ?_ (split_at (rho_le v t) τ x)
  apply prod_congr rfl
  intro i _
  by_cases h : active v t i
  · rw [ite_eq_left h,ite_eq_left (show i.val < rho v t ∨ (layout v).rowLog ≤ i.val from h)]
  · rw [ite_eq_right h,ite_eq_right (show ¬(i.val < rho v t ∨ (layout v).rowLog ≤ i.val) from h)]

theorem selector_rows {p} (t : ConstraintTable) (τ x : List E) (hτ : τ.length = dim v p) (hx : x.length = dim v p) :
    selector v (p := p) t (fun i => τ.getD i.val 0) (fun i => x.getD i.val 0) =
      prodE ((x.take (layout v).rowLog).drop (rho v t)) * eqEval (τ.take (rho v t)) (x.take (rho v t)) * eqEval (τ.drop (layout v).rowLog) (x.drop (layout v).rowLog) := by
  rw [selector_parts,ofFn_getD hx,rowPart,rowPart,posPart,posPart,(row_points v τ hτ t).1,
    (row_points v x hx t).1,(row_points v τ hτ t).2,(row_points v x hx t).2]

theorem selector_leaf {p} (t : ConstraintTable) (pr : Prior v E p) (x : List E) (hx : x.length = dim v p) :
    selector v t (priorPoint v pr t) (fun i => x.getD i.val 0) =
      prodE ((x.take (layout v).rowLog).drop (rho v t)) *
      eqEval (leafPoint v pr t) (x.take (rho v t) ++ x.drop (layout v).rowLog) := by
  rw [selector_parts,ofFn_getD hx]
  change _ * eqEval (rowPart v t _) (List.ofFn _) * eqEval (posPart v _) (List.ofFn _) = _
  rw [(row_points v x hx t).1,(row_points v x hx t).2]
  change _ = _ * eqEval (rowPart v t (priorPoint v pr t) ++ posPart v (priorPoint v pr t)) _
  rw [LeanVM.Protocol.Whir.Complete.eqEval_append]
  · exact mul_assoc _ _ _
  · simp [rowPart,hx,dim]; have := rho_le v t; lia

end
end MldsaGkr.Proof.Protocol.Physical
