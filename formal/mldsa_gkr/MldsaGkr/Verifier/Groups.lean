import MldsaGkr.Verifier.FixedTables
import MldsaGkr.Ledger.Data
import LeanVM.Protocol.Compile.Prog

namespace MldsaGkr.Verifier
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

structure GroupRow where
  name : String
  numerator : Nat
  grind : Nat
  k : Nat
  deriving Inhabited

private def classTable (p : Nat) :=
  (match p with
   | 4 => Data.classes4 | 5 => Data.classes5 | 6 => Data.classes6
   | 7 => Data.classes7 | 8 => Data.classes8 | 9 => Data.classes9
   | 10 => Data.classes10 | 11 => Data.classes11 | 12 => Data.classes12 | _ => []).map
      fun (name,num,g,k) => GroupRow.mk name num g k

private def runs (p : Nat) := match p with
  | 4 => Data.runs4 | 5 => Data.runs5 | 6 => Data.runs6
  | 7 => Data.runs7 | 8 => Data.runs8 | 9 => Data.runs9
  | 10 => Data.runs10 | 11 => Data.runs11 | 12 => Data.runs12 | _ => []

def groups (_n p : Nat) : List GroupRow :=
  let classes := (classTable p).toArray
  (runs p).flatMap fun (i,r) => List.replicate r (classes.getD i default)

end MldsaGkr.Verifier
