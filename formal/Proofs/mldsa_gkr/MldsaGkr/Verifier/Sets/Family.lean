import MldsaGkr.Verifier.Sets.Execution
import MldsaGkr.Verifier.Family

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram LeanVM.Protocol.EndToEnd.Sound

def digestProgram (v : Variant) (n : Nat) : VerifierProgram Bool :=
  if validCount v n then guardedFamily (program v n) else fail

theorem digestProgram_rowsFit (v : Variant) (n : Nat) : RowsFit (digestProgram v n) := by
  unfold digestProgram
  split
  · exact (rows_readWords (Q := fun _ => True) 4 _ fun _ => program_rows v n _).rowsFit
  · exact (show Rows (fun _ => True) (.fail : VerifierProgram Bool) from trivial).rowsFit

def innerAnyProgram (v : Variant) (n p : Nat) : VerifierProgram Bool :=
  if validSize n p then guardedFamily (innerProgram v n p) else fail

theorem after_innerRoot (v : Variant) {n p : Nat} (ok : validSize n p = true) (d : Digest) :
    (innerAnyProgram v n p).after (innerRoot d) = some (innerProgram v n p d) := by
  rw [innerAnyProgram,ite_eq_left ok,after_digestRoot]

theorem nodeAt_innerRoot (v : Variant) {n p : Nat} (ok : validSize n p = true) (d : Digest) :
    Rom.nodeAt (innerAnyProgram v n p) (innerRoot d) = innerProgram v n p d := by
  simp [Rom.nodeAt,after_innerRoot v ok]

theorem digest_after (v : Variant) {n : Nat} (ok : validCount v n) (d : Digest) :
    (digestProgram v n).after (innerRoot d) = some (program v n d) := by
  rw [digestProgram,ite_eq_left ok,after_digestRoot]

end MldsaGkr.Verifier.Sets
