import MldsaGkr.Verifier.FixedTables
import MldsaGkr.Ledger.Data
import LeanVM.Protocol.Compile.Prog

namespace MldsaGkr.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

structure GroupRow where
  grind : Nat
  k : Nat

private def runs (p : Nat) := match p with
  | 4 => Data.runs4 | 5 => Data.runs5 | 6 => Data.runs6
  | 7 => Data.runs7 | 8 => Data.runs8 | 9 => Data.runs9
  | 10 => Data.runs10 | 11 => Data.runs11 | 12 => Data.runs12 | _ => []

def groups (_n p : Nat) : List GroupRow :=
  (runs p).flatMap fun (g,k,r) => List.replicate r ⟨g,k⟩

end MldsaGkr.Verifier
