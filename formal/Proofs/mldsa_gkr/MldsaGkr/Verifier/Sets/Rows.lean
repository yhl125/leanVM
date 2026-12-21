import MldsaGkr.Verifier.Sets.Front
import MldsaGkr.Rows.Domains

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

def tableId (t : ConstraintTable) := tables.idxOf t
def tableData (v : Variant) (t : ConstraintTable) :=
  (Data.rowTemplates v).getD (tableId t) default
def rho (v : Variant) (t : ConstraintTable) := (Data.rowRhos v).getD (tableId t) 0
def base (v : Variant) (region : Nat) := (Data.bases v).getD region 0
def retained (v : Variant) (t : ConstraintTable) (r c : Nat) :=
  base v (4+tableId t) + 2^rho v t * c + r

def columnOffset (v : Variant) (t : ConstraintTable) (r c : Nat) : Nat :=
  let views := (tableData v t).views
  if c < views then
    if t = .sb then retained v .sj (r/256) c else retained v .he 0 c
  else retained v t r (c-views)

def portForm (v : Variant) (t : ConstraintTable) (name : String) (b : Nat) : Form :=
  (((tableData v t).ports.lookup name).getD []).getD b (false, [])

def constraints (t : Data.RowTemplate) (cols pub : List E) : List E :=
  let ev := fun (f : Form) => formEval f ((cols ++ pub).getD · 0)
  t.gates.map (fun (c,a,b) => cols.getD c 0 + ev a * ev b) ++
    t.zeros.map ev ++ t.products.map (fun (a,b) => ev a * ev b)

def publicBit (v : Variant) (t : ConstraintTable) (r b : Nat) : Bool :=
  if b < 8 then r.testBit b else
    match t with
    | .sb => r%256 == 256 - (params v).τ + r/256
    | .hd => r != 0
    | _ => false

def rowPublic (v : Variant) (t : ConstraintTable) (r : Nat) : List E :=
  let p := params v
  let tag := 2 ^ Data.kindShift v
  let extra := match t with
    | .sb | .hd => (List.range 9).map fun b => if publicBit v t r b then (1 : E) else 0
    | _ => []
  let (mask, w) : Bool × Nat := match t with
    | .xa => (r/512 < p.k*p.l && r%512 < 336, tag + r/512*2^32)
    | .sc => (r < 264, 2*tag)
    | .hd => (r < p.ω, 3*tag)
    | .ah => (r < p.k*p.l*256, tag + r/256*2^32 + r%256*2^23)
    | .sj => (r < p.τ, 2*tag + r*2^23)
    | .rd => (r < p.k*256, 3*tag + r/256*2^23 + r%256)
    | _ => (false, 0)
  extra ++ [if mask then 1 else 0, eOfNat w]

def rowLeaf (v : Variant) (t : ConstraintTable) (cols pub : List E) (pos β : E) : E :=
  let bit := fun name i => formEval (portForm v t name i) (cols.getD · 0)
  let word := fun name k shift =>
    sumE ((List.range k).map fun i => eOfNat (2^(shift+i)) * bit name i)
  let (gate, val) : E × E := match t with
    | .xa => (bit "em" 0, word "v" 23 0 + word "ord" 8 23)
    | .sc => (bit "eff" 0, word "y" 8 0 + word "n" 6 23)
    | .hd => (bit "active" 0, word "y" 8 0 + word "poly" 3 23)
    | .ah => (1, word "v" 23 0)
    | .sj => (1, word "J" 8 0)
    | _ => (bit "h" 0, 0)
  1 + pub.getD (pub.length-2) 0 * gate * (1 + β + pub.getD (pub.length-1) 0 + val + pos)

def sources : List ConstraintTable := [.xa,.sc,.hd,.ah,.sj,.rd]

def terminal (v : Variant) (r tau alpha : List E) (β : E) (leaves : List PointClaim)
    (cols : List (List E)) : E := Id.run do
  let log := (layout v).rowLog
  let y := r.drop log
  let pos := sumE (y.zipIdx.map fun (a,i) => eOfNat (2^(40+i)) * a)
  let mut acc : E := 0
  let mut off := 0
  for (t,c) in tables.zip cols do
    let k := rho v t
    let x := r.take k
    let pad := prodE ((r.take log).drop k)
    let pub := (eqKernel x).zipIdx.foldl (fun a (w,j) =>
      List.zipWith (· + ·) a ((rowPublic v t j).map (w * ·))) (List.replicate (rowPublic v t 0).length 0)
    let residuals := constraints (tableData v t) c pub
    acc := acc + pad * eqEval (tau.take k) x * eqEval (tau.drop log) y * dot (alpha.drop off) residuals
    off := off + residuals.length
    if let some j := sources.idxOf? t then
      let (pt, _) := leaves.getD j ([], 0)
      acc := acc + pad * alpha.getD ((layout v).equations+j) 0 * eqEval pt (x ++ y) * rowLeaf v t c pub pos β
  return acc

set_option genSizeOf false
set_option genInjectivity false
structure Opening where
  table : Nat
  column : Nat
  start : Nat
  axis : Nat
  width : Nat

def openingLayout (v : Variant) : List Opening :=
  (tables.flatMap fun t =>
    let a := tableData v t
    (List.range (a.columns-a.views)).map fun j =>
      ⟨tableId t, j+a.views, retained v t 0 j, 0, rho v t⟩) ++
    (List.range 11).map fun j => ⟨5, j, retained v .sj 0 j, 8, 6⟩

def rowcheckFrag (v : Variant) (p : Nat) (β : E) (leaves : List PointClaim) :
    VerifierProgram (List RowOpening) := do
  let dim := (layout v).rowLog+p
  let g := (layout v).equations
  grindProofOfWork (grindingBits (dim + g + 5))
  let tau ← sampleChallenges dim
  let alpha := powers (← sampleChallenge) (g+6)
  let (r, c) ← sumcheck (dot (alpha.drop g) (leaves.map Prod.snd)) 5 (List.replicate dim none)
  let xs ← (Data.rowTemplates v).mapM fun t => readScalars (t.columns - t.views)
  let sb ← readScalars 11
  let cols := xs.zipIdx.map fun (a,i) => match i with
    | 5 => sb ++ a
    | 6 => ((xs.getD 7 []).take (tableData v .hd).views) ++ a
    | _ => a
  require (terminal v r tau alpha β leaves cols = c)
  let y := r.drop (layout v).rowLog
  return (openingLayout v).map fun o =>
    ⟨o.start, (r.drop o.axis).take o.width, y, (cols.getD o.table []).getD o.column 0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem row_dimensions (v : Variant) :
    sources.map tableId = [2,3,6,8,4,0] ∧ sources.map (rho v) = Data.productRhos v ∧
    (tables.map fun t =>
      let a := tableData v t
      (rho v t,a.columns-a.views,a.gates.length+a.zeros.length+a.products.length)) =
      (MldsaGkr.Rows.Parametric.regions (params v)).map Prod.snd ∧
    ((Data.rowTemplates v).map fun t => t.gates.length+t.zeros.length+t.products.length).sum =
      (layout v).equations ∧ (openingLayout v).length = (layout v).openings ∧
    Data.wiringDimensions v = MldsaGkr.Rows.Parametric.dimensions (params v) := by
  cases v <;> decide +kernel

end MldsaGkr.Verifier.Sets
