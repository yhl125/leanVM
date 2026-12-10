import MldsaGkr.Rows.Arithmetic
import MldsaGkr.Rows.Templates
import MLDSA.Lemmas.ZEncoding.Norm

namespace MldsaGkr.Rows
open MLDSA.Spec MLDSA.Lemmas.ZEncoding Gates

/-- ResponseBits from the beginning of the z field (after the 32-byte challenge). -/
def zColumns (packed : ZBytes) (i : Fin l) (j : Fin n) (b : Nat) : Bool :=
  (BytesToBits packed.val)[4608*i.val+18*j.val+b]!

end MldsaGkr.Rows
