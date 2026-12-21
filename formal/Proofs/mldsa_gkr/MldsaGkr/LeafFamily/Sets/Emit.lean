import MldsaGkr.LeafFamily.Sets.Selection
import MldsaGkr.LeafFamily.Sets.Padding

namespace MldsaGkr.LeafFamily.Sets
open Contraction.Sets

def tagIndex : Lane → Nat
  | .ml44 => 641
  | .wide .dsa65 => 1089
  | .wide .dsa87 => 1921

def tagLine (l : Lane) : String :=
  s!"    rhs += (theta ** 17 * ht[GEN ** {tagIndex l}]) * (1915709025 + idx + 33554432 * pad)"

def selectionText (l : Lane) (f : Fin 4) : String :=
  if f.val = 3 then "" else
    let k := familyK l 0 f
    s!"    pack = mldsa_replace(pack, u, pg * INV_GEN ** 4, GEN ** {k-10}, pg * GEN ** {k-4})"

def fragments (l : Lane) := tagLine l :: List.ofFn (selectionText l)

end MldsaGkr.LeafFamily.Sets
