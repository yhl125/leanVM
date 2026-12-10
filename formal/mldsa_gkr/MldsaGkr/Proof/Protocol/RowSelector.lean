import MldsaGkr.Proof.Protocol.RowPublic
import LeanVM.Protocol.RingVerifier
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Ring
open LeanVM.Protocol.EndToEnd.Front Finset
noncomputable section
set_option maxRecDepth 8192

def rowPart {p} (t : ConstraintTable) (r : Fin (dim p) → E) := List.ofFn (fun i => r (low t i))
def posPart {p} (r : Fin (dim p) → E) := List.ofFn (fun i : Fin p => r (i.natAdd 14))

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

set_option maxHeartbeats 800000 in
theorem selector_parts {p} (t : ConstraintTable) (τ x : Fin (dim p) → E) :
    selector t τ x = prodE (((List.ofFn x).take 14).drop (rho t)) *
      eqEval (rowPart t τ) (rowPart t x) * eqEval (posPart τ) (posPart x) := by
  row_widths t with a m width =>
    simp only [selector,active,rowPart,low,posPart,width]
    exact split_selector (a := a) (m := m) (p := p) τ x

theorem selector_rows {p} (t : ConstraintTable) (τ x : List E) (hτ : τ.length = dim p) (hx : x.length = dim p) :
    selector (p := p) t (fun i => τ.getD i.val 0) (fun i => x.getD i.val 0) =
      prodE ((x.take 14).drop (rho t)) * eqEval (τ.take (rho t)) (x.take (rho t)) * eqEval (τ.drop 14) (x.drop 14) := by
  rw [selector_parts,ofFn_getD hx,rowPart,rowPart,posPart,posPart,(row_points τ hτ t).1,
    (row_points x hx t).1,(row_points τ hτ t).2,(row_points x hx t).2]

theorem selector_leaf {p} (t : ConstraintTable) (pr : Prior E p) (x : List E) (hx : x.length = dim p) :
    selector t (priorPoint pr t) (fun i => x.getD i.val 0) =
      prodE ((x.take 14).drop (rho t)) *
      eqEval (ProductDescent.leafPoint pr t) (x.take (rho t) ++ x.drop 14) := by
  rw [selector_parts,ofFn_getD hx]
  change _ * eqEval (rowPart t _) (List.ofFn _) * eqEval (posPart _) (List.ofFn _) = _
  rw [(row_points x hx t).1,(row_points x hx t).2]
  change _ = _ * eqEval (rowPart t (priorPoint pr t) ++ posPart (priorPoint pr t)) _
  rw [LeanVM.Protocol.Whir.Complete.eqEval_append]
  · exact mul_assoc _ _ _
  · simp [rowPart,hx,dim]; have := rho_le t; lia

end
end MldsaGkr.Proof.Protocol

