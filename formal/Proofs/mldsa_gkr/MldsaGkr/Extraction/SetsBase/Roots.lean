import MldsaGkr.Extraction.SetsBase.Replay
import MldsaGkr.Extraction.Roots

namespace MldsaGkr.Extraction.SetsBase
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)

def rootCount (p : Params) (hp : Wide p) (d : Nat) : Nat := (skInner p hp d).countP isCommitOp

end MldsaGkr.Extraction.SetsBase
