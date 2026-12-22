import Spec.Prover.Script
import MldsaGkr.Reduction.ProductTreeStep.Root
import MldsaGkr.Verifier.FrontFacts

namespace MldsaGkr.Prover

open LeanVM.Parameters
open LeanVM.Prover (Script)
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction.ProductTreeStep
open MldsaGkr.Reduction.ProductTreeStep.Physical (rowLog)
open MldsaGkr.Verifier (PointClaim pinE_embed)

abbrev Kind := MldsaGkr.Bridge.PhysicalProducts.Table
def kinds : List Kind := [.xa, .sc, .hd, .ah, .sj, .rd]

namespace Product

-- Keep the array in data. Returning a function here lets Lean lift the index
-- into the constructor and rebuild the array at every lookup.
structure Cache where
  xs : Array E
  source : Table E

def cache (n : Nat) (a : Table E) : Cache :=
  ⟨Array.ofFn (n := 2^n) fun i => a i.val, a⟩

/-- Preserve the total table even outside the active cube. -/
def Cache.read (c : Cache) (i : Nat) : E :=
  if h : i < c.xs.size then c.xs[i] else c.source i

/-- Leaves first. Build every parent array once, before sending the roots. -/
def layers : Nat → Table E → List (Table E)
  | 0, a => [a]
  | n+1, a => a :: layers n (cache n (parent a)).read

structure Tree where
  depth : Nat
  levels : List (Table E)

def Tree.layer (t : Tree) (i : Nat) : Table E := t.levels.getD i (fun _ => 1)
def Tree.root (t : Tree) : E := t.layer t.depth 0

def tree {p : Nat} (g : Stack (2^p)) (β : E) (k : Kind) : Tree :=
  let a := (Physical.leaves pinE_embed g β k).toArray
  let d := rowLog k + p
  ⟨d, layers d fun i => a[i]?.getD 1⟩

/-- Equality mode sends the linear and quadratic coefficients. The head coordinate
is used only by the reader to recover the constant from its running claim. -/
def rounds : List E → Table E → Table E → Script (List E × E × E)
  | [], a, b => .ret ([], a 0, b 0)
  | _ :: rs, a, b => do
    Script.sendE (honest₁ rs a b)
    Script.sendE (honest₂ rs a b)
    let c ← Script.sampleE
    let (x, l, u) ← rounds rs (cache rs.length (fold c a)).read (cache rs.length (fold c b)).read
    return (c :: x, l, u)

def descend (t : Tree) : Nat → PointClaim → Script PointClaim
  | 0, c => .ret c
  | n+1, (point, _) => do
    let child := t.layer n
    let (x, l, u) ← rounds point (lo child) (hi child)
    Script.sendE l
    Script.sendE u
    let y ← Script.sampleE
    descend t n (y :: x, l + y * (l + u))

def walk : List Tree → Script (List PointClaim)
  | [] => .ret []
  | t :: ts => do
    let c ← descend t t.depth ([], t.root)
    let cs ← walk ts
    return c :: cs

end Product

def productScript (p : Nat) (g : Stack (2 ^ p)) :
    Script (E × List MldsaGkr.Verifier.PointClaim) := do
  let β ← Script.sampleE
  let trees := kinds.map (Product.tree g β)
  Script.sendList (trees.map Product.Tree.root)
  let cs ← Product.walk trees
  return (β, cs)

end MldsaGkr.Prover
