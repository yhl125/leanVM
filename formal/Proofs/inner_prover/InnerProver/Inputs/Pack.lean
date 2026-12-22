import InnerProver.Inputs.Lattice

namespace MldsaGkr.Prover.Inputs
open Bridge.ConstraintWiring Bridge.PhysicalGadgets Bridge.Records
open MLDSA.Spec (q)

def cell (x : Int) : Nat := if x == 1 then 1 else if x == -1 then 2 else 0

def selection (w : Position) (step : Nat) : Nat :=
  let j := w.ranks.getD step 0
  let sign := if step < 39 then (w.ball[step/8]!.toNat >>> (step%8))%2 else 0
  let cells := w.cells[min 39 step]!
  j + (sign <<< 8) + (cell cells[j]! <<< 9)

def ends (x : Signed) : Nat :=
  (List.range 4).foldl (fun a i => a + (x.sig[2416+i]!.toNat <<< (8*i))) 0

-- Only the primary columns are packed here. Public bits are supplied by the verifier model.
def row (x : Signed) (w : Position) (t : Table) (r ord : Nat) : Nat × Nat :=
  let i := r/256
  let k := r%256
  match t with
  | .rd =>
    let v := (w.transforms[4+i]!.layers[0]!)[k]!
    let a := v+95231
    (v + ((w.hints[i]!)[k]!.toNat <<< 23) + ((a/190464) <<< 24) + ((a%190464) <<< 30), ord)
  | .zd => ((131072 - (w.z[i]!)[k]!).toNat, ord)
  | .xa =>
    let u := r%512
    let before := if u == 0 then 0 else ord
    let v := if u < 336 then w.candidates[336*(r/512)+u]! else q
    (v + (before <<< 23), before + (decide (v < q)).toNat)
  | .sc =>
    let y := (w.ball.getD (8+r) 255).toNat
    (y + (ord <<< 8), ord + (decide (ord < 39 ∧ y ≤ 217+ord)).toNat)
  | .sj => (selection w r, ord)
  | .sb => (selection w i + (cell (w.cells[min 39 i]!)[k]! <<< 11), ord)
  | .hd =>
    let y := if r < 80 then x.sig[2336+r]!.toNat else 0
    let prev := if 0 < r && r < 80 then x.sig[2335+r]!.toNat else 0
    (ends x + (y <<< 32) + (prev <<< 40), ord)
  | .he => (ends x, ord)
  | .ah => (w.matrix[r]!, ord)

def planes (xs : Poly) (first width : Nat) : Words := Id.run do
  let mut out := Array.replicate width (0 : UInt64)
  for j in [:min 64 (xs.size-first)] do
    let x := xs[first+j]!.toUInt64
    for b in [:width] do
      out := out.set! b (out[b]! ||| (((x >>> b.toUInt64) &&& 1) <<< j.toUInt64))
  return out

-- Commit the actual AND result in allocation order. The final residuals include products.
def complete (mask : UInt64) (cols : Words) : Rows.Circuit UInt64 → Option Words
  | .ret (zeros, _) => if zeros.all (fun v => v &&& mask == 0) then some cols else none
  | .gate a b next => complete mask (cols.push (a &&& b)) (next (a &&& b))

def tableWords (ws : Words) (x : Signed) (w : Position) (t : Table) : Option Words := do
  let mut out := ws
  let mut ord := 0
  let width := min 64 t.height
  let mask := if width == 64 then ~~~(0 : UInt64) else 1
  let views := match t with
    | .sb => 11
    | .hd => 32
    | _ => 0
  for first in [0:t.height:64] do
    let mut values := #[]
    for r in [first:first+width] do
      let (v, next) := row x w t r ord
      values := values.push v
      ord := next
    let cols := planes values 0 t.primary
    let pub := fun b => (List.range width).foldl (fun a j =>
      if publicBit t (first+j) b then a ||| ((1 : UInt64) <<< j.toUInt64) else a) 0
    let full ← complete mask cols (template t (fun b => cols[b]!) pub)
    guard (full.size == t.primary+t.gates)
    for c in [views:full.size] do
      let bit := columnOffset t first c
      let j := bit/64
      out := out.set! j (out[j]! ||| ((full[c]! &&& mask) <<< (bit%64).toUInt64))
  return out

def writePlanes (ws : Words) (xs : Poly) (width : Nat) (base : Nat → Nat) :
    Words := Id.run do
  let mut out := ws
  for first in [0:xs.size:64] do
    let cols := planes xs first width
    for b in [:width] do
      out := out.set! ((base b + first)/64) cols[b]!
  return out

def pack (x : Signed) : Option Words := do
  let (ws, w) ← position x
  let mut out := putBytes ws Field.pk.base x.pk.toArray
  out := putBytes out Field.msg.base x.msg.toArray
  out := putBytes out Field.sig.base x.sig.toArray
  out := putBytes out 1783296 (#[0,0] ++ x.msg.toArray)
  out := putBytes out 1318912 w.digits
  for t in [Table.rd, .zd, .xa, .sc, .sj, .sb, .hd, .he, .ah] do
    out ← tableWords out x w t
  for m in [:13] do
    let tr := w.transforms[m]!
    for h in [:8] do
      out := writePlanes out tr.layers[h+1]! 23 (outputBase m h)
      out := writePlanes out tr.aux[h]! 26 (auxBase m h)
  return writePlanes out w.quotients 26 quotientBase

end MldsaGkr.Prover.Inputs
