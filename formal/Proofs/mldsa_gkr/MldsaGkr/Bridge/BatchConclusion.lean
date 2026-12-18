import MldsaGkr.Bridge.MatrixBinding
import MldsaGkr.Bridge.StatementTree

namespace MldsaGkr.Bridge.BatchConclusion
open Records StatementTree
open MatrixBinding (wordView)

/-- The address retains its numeric value when the padded size is written as a power. -/
def reindex {P Q : Nat} (h : P = Q) (g : Stack Q) : Stack P :=
  fun a => g (a.cast (congrArg (· * 65536) h))

theorem wordView_reindex {P Q : Nat} (h : P = Q) (g : Stack Q) :
    wordView (reindex h g) = wordView g := by
  subst Q
  rfl

theorem readField_reindex {P Q : Nat} (h : P = Q) (g : Stack Q) (i : Fin Q) (f : Field) :
    readField (reindex h g) (i.cast h.symm) f = readField g i f := by
  subst Q
  rfl

def realPosition (n : Shape) (j : Fin n.val) : Fin n.size :=
  j.castLE ((Nat.le_nextPowerOfTwo n.val).trans (Nat.le_max_right _ _))

end MldsaGkr.Bridge.BatchConclusion
