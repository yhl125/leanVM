import MldsaGkr.Reduction.ProductDescent.Tree
import MldsaGkr.Reduction.RowConstraints.Polynomial

namespace MldsaGkr.Reduction.ProductDescent
open MldsaGkr.Bridge Records ProductTreeStep ProductShift
noncomputable section
variable {E : Type*} [Field E] {p : ℕ}

def rowTable : Tree → ConstraintWiring.Table
  | .xa => .xa | .sc => .sc | .hd => .hd | .ah => .ah | .sj => .sj | .rd => .rd

/-- Recover the native compact point from the two coordinate blocks read by the constraint table. -/
def leafPoint (pr : RowConstraints.Prior E p) (t : ConstraintWiring.Table) :=
  List.ofFn (fun i => RowConstraints.priorPoint pr t (RowConstraints.low t i)) ++
    List.ofFn (fun j : Fin p => RowConstraints.priorPoint pr t (j.natAdd 14))

private theorem compact_prior (pr : RowConstraints.Prior E p) (t : ConstraintWiring.Table) :
    leafPoint pr t = List.ofFn (pr.leafRow t) ++ List.ofFn (pr.leafPos t) := by
  have pos (j : Fin p) : ¬14 + j.val < RowConstraints.rho t := by have := RowConstraints.rho_le t; lia
  simp [leafPoint, RowConstraints.priorPoint, RowConstraints.low, Fin.val_natAdd, pos]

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

end
end MldsaGkr.Reduction.ProductDescent
