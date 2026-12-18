import Lean.Data.Json
import MldsaGkr.LeafFamily.Intervals
import MldsaGkr.LeafFamily.Selection

namespace MldsaGkr.LeafFamily

private def atIndex (name : String) (j : Nat) := s!"{name}[GEN ** {j}]"

private def selectorText (p : Nat) (b : Block) : String :=
  let factors := (List.range (p-b.width)).map fun offset =>
    let j := b.width+offset
    let t := atIndex "tp" j
    if b.base.testBit j then t else s!"(1 + {t})"
  if factors.isEmpty then "1" else " * ".intercalate factors

def tagLine (p n : Nat) : String :=
  let terms := (intervals n (2^p)).map (selectorText p)
  let pad := if terms.isEmpty then "0" else " + ".intercalate terms
  let idx := " + ".intercalate ((List.range p).map fun j => s!"{2^(32+j)} * {atIndex "tp" j}")
  let r := 0x722f6661
  let s := 0x702f6661
  s!"    rhs += (theta ** 17 * {atIndex "ht" 641}) * ({r} + {idx} + {r ^^^ s} * ({pad}))\n"

def selectionText (p : Nat) (f : Fin 4) : String :=
  if f.val = 3 then "" else
    let lines := (familyStores p f).map fun (j, src) =>
      let rhs := match src with
        | .u i => atIndex "u" i
        | .pack i => atIndex "pack" i
      s!"    {atIndex "selected" j} = {rhs}"
    "\n".intercalate ([s!"    selected = HeapBuf({familyK p f-4})"] ++ lines ++ ["    pack = selected", ""])

def fragments (p n : Nat) := tagLine p n :: List.ofFn (selectionText p)

end MldsaGkr.LeafFamily

/-- One JSON array per input pair. Newlines and indentation inside each string are data. -/
def main : IO Unit := do
  let stdin ← IO.getStdin
  let out ← IO.getStdout
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let [ps,ns] := line.trimAscii.toString.splitOn " " | throw (IO.userError "expected p n")
    let some p := ps.toNat? | throw (IO.userError "invalid depth")
    let some n := ns.toNat? | throw (IO.userError "invalid count")
    out.putStrLn (Lean.toJson (MldsaGkr.LeafFamily.fragments p n)).compress
