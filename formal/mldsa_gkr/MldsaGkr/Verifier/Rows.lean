import MldsaGkr.Verifier.Front
import MldsaGkr.Bridge.ConstraintWiring.Rows

namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open MldsaGkr.Bridge.ConstraintWiring

abbrev ConstraintTable := MldsaGkr.Bridge.ConstraintWiring.Table

def tables : List ConstraintTable := [.rd,.zd,.xa,.sc,.sj,.sb,.hd,.he,.ah]

def tableData (t : ConstraintTable) : Data.RowTemplate :=
  match t with
  | .rd => Data.rowRounding | .zd => Data.rowResponse | .xa => Data.rowMatrixAccept
  | .sc => Data.rowSampleChallenge | .sj => Data.rowSampleIndex | .sb => Data.rowSparseBall
  | .hd => Data.rowHintDecode | .he => Data.rowHintEnds | .ah => Data.rowAcceptedOutput

abbrev Form := Bool × List Nat

def portForm (t : ConstraintTable) (name : String) (b : Nat) : Form :=
  (((tableData t).ports.lookup name).getD []).getD b (false, [])

def formEval (f : Form) (v : Nat → E) : E := (if f.1 then 1 else 0) + sumE (f.2.map v)

private def constraints (t : Data.RowTemplate) (cols pub : List E) : List E :=
  let ev := fun (f : Form) => formEval f ((cols ++ pub).getD · 0)
  t.gates.map (fun (c,a,b) => cols.getD c 0 + ev a * ev b) ++
    t.zeros.map ev ++ t.products.map (fun (a,b) => ev a * ev b)

private def rowPublic (t : ConstraintTable) (r : Nat) : List E :=
  let extra := match t with
    | .sb | .hd => (List.range 9).map fun b => if publicBit t r b then (1 : E) else 0
    | _ => []
  let (mask, w) : Bool × Nat := match t with
    | .xa => (r%512 < 336, 2^36 + (r/512)*2^32)
    | .sc => (r < 264, 2*2^36)
    | .hd => (r < 80, 3*2^36)
    | .ah => (true, 2^36 + r/256*2^32 + r%256*2^23)
    | .sj => (r < 39, 2*2^36 + r*2^23)
    | .rd => (true, 3*2^36 + r/256*2^23 + r%256)
    | _ => (false, 0)
  extra ++ [if mask then 1 else 0, eOfNat w]

private def rowLeaf (t : ConstraintTable) (cols pub : List E) (pos β : E) : E :=
  let bit := fun name i => formEval (portForm t name i) (cols.getD · 0)
  let word := fun name k shift =>
    sumE ((List.range k).map fun i => eOfNat (2^(shift+i)) * bit name i)
  let (gate, val) : E × E := match t with
    | .xa => (bit "em" 0, word "v" 23 0 + word "ord" 8 23)
    | .sc => (bit "eff" 0, word "y" 8 0 + word "n" 6 23)
    | .hd => (bit "active" 0, word "y" 8 0 + word "poly" 2 23)
    | .ah => (1, word "v" 23 0)
    | .sj => (1, word "J" 8 0)
    | _ => (bit "h" 0, 0)
  1 + pub.getD (pub.length-2) 0 * gate * (1 + β + pub.getD (pub.length-1) 0 + val + pos)

structure RowOpening where
  base : Nat
  point : List E
  position : List E
  value : E

private def terminal (r tau alpha : List E) (β : E) (leaves : List PointClaim)
    (cols : List (List E)) : E := Id.run do
  let y := r.drop 14
  let pos := sumE (y.zipIdx.map fun (v,i) => eOfNat (2^(40+i)) * v)
  let sources : List ConstraintTable := [.xa,.sc,.hd,.ah,.sj,.rd]
  let mut acc : E := 0
  let mut off := 0
  for (t,c) in tables.zip cols do
    let rho := t.height.log2
    let x := r.take rho
    let pad := prodE ((r.take 14).drop rho)
    let data := tableData t
    let pub := ((eqKernel x).zipIdx).foldl (fun a (w,j) =>
      List.zipWith (· + ·) a ((rowPublic t j).map (w * ·))) (List.replicate (rowPublic t 0).length 0)
    let residuals := constraints data c pub
    acc := acc + pad * eqEval (tau.take rho) x * eqEval (tau.drop 14) y * dot (alpha.drop off) residuals
    off := off + residuals.length
    if let some k := sources.idxOf? t then
      let (pt, _) := leaves.getD k ([], 0)
      acc := acc + pad * alpha.getD (451+k) 0 * eqEval pt (x ++ y) * rowLeaf t c pub pos β
  return acc

def rowcheckFrag (p : Nat) (β : E) (leaves : List PointClaim) : VerifierProgram (List RowOpening) := do
  let dim := 14+p
  grindProofOfWork (grindingBits (dim + 451 + 5))
  let tau ← sampleChallenges dim
  let alpha := powers (← sampleChallenge) 457
  let (r, c) ← sumcheck (dot (alpha.drop 451) (leaves.map Prod.snd)) 5 (List.replicate dim none)
  let xs ← Data.rowTemplates.mapM fun t => readScalars (t.columns - t.views)
  let sb ← readScalars 11
  let cols := xs.zipIdx.map fun (v,i) => match i with
    | 5 => sb ++ v
    | 6 => ((xs.getD 7 []).take 32) ++ v
    | _ => v
  require (terminal r tau alpha β leaves cols = c)
  let y := r.drop 14
  let os := (tables.zip xs).flatMap fun (t, vs) => vs.zipIdx.map fun (v,j) =>
    (⟨columnOffset t 0 ((tableData t).views+j), r.take t.height.log2, y, v⟩ : RowOpening)
  return os ++ sb.zipIdx.map fun (v,j) => ⟨columnOffset .sj 0 j, (r.take 14).drop 8, y, v⟩

end MldsaGkr.Verifier
