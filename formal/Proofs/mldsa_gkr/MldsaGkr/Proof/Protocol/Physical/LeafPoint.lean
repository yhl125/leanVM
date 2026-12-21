import MldsaGkr.Proof.Protocol.Physical.RowTarget
import MldsaGkr.Proof.Protocol.Physical.Product

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable PointClaim pinE_embed)
open Verifier.Sets (rho sources)
open Reduction.RowConstraints (Item)
open Row
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
variable (v : Variant)

open MldsaGkr.Reduction
open ProductDescent (Tree rowTable)
open Bridge.Sets (Stack position)
open Reduction.ProductTreeStep.Physical (factor)

theorem leafTable_at (p : MLDSA.Spec.Params) {d} (g : Stack (2^d)) (β : E)
    (t : Tree) (i : Fin (2^d)) (u : Nat) (hu : u < 2^Reduction.Sets.rowLog p t) :
    leafTable p g β t (u+2^Reduction.Sets.rowLog p t*i.val) =
      factor pinE_embed β ((Reduction.Sets.rowToken p g t i u).map Bridge.Sets.encode) := by
  delta leafTable Reduction.Sets.committed
  simp only [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hu,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hu,dite_eq_left i.isLt]

variable {p : Nat}

def leafPoint (pr : Prior v E p) (t : ConstraintTable) :=
  List.ofFn (fun i => priorPoint v pr t (low v t i)) ++
    List.ofFn (fun j : Fin p => priorPoint v pr t (j.natAdd (layout v).rowLog))

private theorem compact_prior (pr : Prior v E p) (t : ConstraintTable) :
    leafPoint v pr t = List.ofFn (pr.leafRow t) ++ List.ofFn (pr.leafPos t) := by
  have pos (j : Fin p) : ¬(layout v).rowLog + j.val < rho v t := by have := rho_le v t; lia
  simp [leafPoint, priorPoint, low, Fin.val_natAdd, pos]

private theorem split_point (xs : List E) (a b : ℕ) (len : xs.length = a + b) :
    (List.ofFn fun i : Fin a => xs[i.val]?.getD 0) ++
      (List.ofFn fun i : Fin b => xs[a+i.val]?.getD 0) = xs := by
  let f (i : Fin (a+b)) := xs[i.val]?.getD 0
  calc
    _ = List.ofFn f := by rw [List.ofFn_add]; rfl
    _ = xs := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hj
        simp [f, List.getElem?_eq_getElem hj]
private theorem shape_at {p : Nat} {cs : List PointClaim}
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos v).map (·+p))
    {t : Tree} {x : PointClaim} (hm : (t,x) ∈ ProductDescent.tables.zip cs) :
    cs.getD (sources.idxOf (rowTable t)) ([],0) = x ∧ x.1.length = rho v (rowTable t)+p := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
  have j6 : j < 6 := (List.length_zip ▸ hj).trans_le (Nat.min_le_left ..)
  have hjt : j < ProductDescent.tables.length := j6
  have hjc : j < cs.length := (List.length_zip ▸ hj).trans_le (Nat.min_le_right ..)
  rw [List.getElem_zip] at he
  cases he
  have align : ∀ k : Fin 6, sources.idxOf (rowTable ProductDescent.tables[k.val]) = k.val ∧
    ((Verifier.Sets.Data.productRhos v)[k.val]'(by cases v <;> exact k.isLt)) = rho v (rowTable ProductDescent.tables[k.val]) := by
    cases v <;> intro k <;> fin_cases k <;> exact ⟨rfl,rfl⟩
  obtain ⟨eq,ht⟩ := align ⟨j,j6⟩
  constructor
  · rw [eq,List.getD_eq_getElem _ _ hjc]
  · have at' := congrArg (fun l : List Nat => l[j]?) shape
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hjc,List.getElem?_eq_getElem
      (show j < (Verifier.Sets.Data.productRhos v).length by cases v <;> exact j6),Option.map_some,Option.some.injEq,ht] using at'

theorem product_row_prior {p} (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos v).map (·+p)) {t : Tree} {x : PointClaim}
    (hm : (t,x) ∈ ProductDescent.tables.zip cs) :
    let pr := rowPrior v (p := p) β cs
    (leafPoint v pr (rowTable t), pr.claimed (rowTable t)) = x := by
  obtain ⟨idx,len⟩ := shape_at v shape hm
  dsimp only
  rw [compact_prior]
  dsimp only [rowPrior]
  rw [idx]
  exact Prod.ext (split_point x.1 _ _ len) rfl

end
end MldsaGkr.Proof.Protocol.Physical
