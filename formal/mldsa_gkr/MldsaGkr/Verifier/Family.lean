import MldsaGkr.Verifier.Program
import LeanVM.Protocol.EndToEnd.Sound.Statements

namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Sound

def digestProgram (n : Nat) (s : Schedule (depth n)) : VerifierProgram Bool :=
  readWords 4 fun ws => program n s (Vector.ofFn fun i => (ws.getD i.val 0).lane)

theorem digestProgram_rowsFit (n : Nat) (s : Schedule (depth n)) :
    RowsFit (digestProgram n s) :=
  (rows_readWords (Q := fun _ => True) 4 _ fun _ => program_rows n s _).rowsFit

end MldsaGkr.Verifier
