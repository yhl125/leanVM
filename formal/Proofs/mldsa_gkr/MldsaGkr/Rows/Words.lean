import MldsaGkr.Rows.Circuit

namespace MldsaGkr.Rows

namespace Gates
variable {B : Type} [Inhabited B] [XorOp B] [AndOp B] [Complement B]

def andBit (x y : B) : Program B B := .gate x y .ret

def constant (x w : Nat) : List B :=
  (bits x w).map (fun b => if b then ~~~(default : B) else default)

def add (w : Nat) (xs ys : List B) (cin : B) : Program B (List B × B) :=
  match w with
  | 0 => pure ([], cin)
  | n+1 => do
    let p := xs.headD default
    let q := ys.headD default
    let t ← andBit (p ^^^ cin) (q ^^^ cin)
    let (bs, carry) ← add n xs.tail ys.tail (t ^^^ cin)
    return ((p ^^^ q ^^^ cin) :: bs, carry)

def sub (w : Nat) (xs ys : List B) : Program B (List B × B) :=
  add w xs ((ys ++ List.replicate (w-ys.length) default).map (~~~ ·)) (~~~(default : B))

def mux (sel : B) : List B → List B → Program B (List B)
  | h :: hs, l :: ls => do
    let b ← andBit sel (h ^^^ l)
    let bs ← mux sel hs ls
    return (l ^^^ b) :: bs
  | _, _ => pure []

def xorAt (mask : Nat) (bs : List B) (flag : B) : List B :=
  bs.zipIdx.map fun (b,i) => if mask.testBit i then b ^^^ flag else b

def rdDigit (t : List B) (pos0 h : B) : Program B (List B) := do
  let z : B := default
  let e44 ← andBit (← andBit t[2]! t[3]!) (← andBit t[5]! (~~~t[4]!))
  let r1 := xorAt 44 t e44
  let pos ← andBit pos0 (~~~e44)
  let (inc, _) ← add 6 r1 (constant 1 6) z
  let w43 ← andBit (← andBit (← andBit r1[0]! r1[1]!) (← andBit r1[3]! r1[5]!))
    (← andBit (~~~r1[2]!) (~~~r1[4]!))
  let up := xorAt 44 inc w43
  let (dec, _) ← sub 6 r1 (constant 1 6)
  let zero ← andBit (← andBit (← andBit (~~~r1[0]!) (~~~r1[1]!))
    (← andBit (~~~r1[2]!) (~~~r1[3]!))) (← andBit (~~~r1[4]!) (~~~r1[5]!))
  let down := xorAt 20 dec zero
  mux h (← mux pos up down) r1

def scaledT (t : List B) : Program B (List B) :=
  [11, 13, 14, 15, 17].foldlM (fun acc sh => do
    return (← add 24 acc (List.replicate sh default ++ t ++ List.replicate (18-sh) default)
      default).1) (List.replicate 24 default)

def rdWords (r : List B) (h : B) (t v : List B) : Program B (Outputs B) := do
  let z : B := default
  let (_, geQ) ← sub 24 (r ++ [z]) (constant 8380417 24)
  let (lhs, lc) ← add 23 r (constant 95231 23) z
  let acc ← scaledT t
  let (rhs, _) ← add 24 acc (v ++ List.replicate 6 z) z
  let (_, geV) ← sub 18 v (constant 190464 18)
  let (_, pos0) ← sub 18 v (constant 95232 18)
  let digit ← rdDigit t pos0 h
  return (geQ :: ((lhs ++ [lc]).zipWith (· ^^^ ·) rhs ++ [geV]),
    [("r",r), ("h",[h]), ("t",t), ("v",v), ("digit",digit)])

def rd (col : Nat → B) :=
  rdWords (wires col 0 23) (col 23) (wires col 24 6) (wires col 30 18)

def zd (col : Nat → B) : Program B (Outputs B) := do
  let f := wires col 0 18
  let (u, _) ← sub 24 (constant (8380417 + 131072) 24) f
  let (d, ge) ← sub 24 u (constant 8380417 24)
  let zc ← mux ge (d.take 23) (u.take 23)
  let (_, lo) ← sub 18 f (constant 79 18)
  let (_, hi) ← sub 18 f (constant 262066 18)
  return ([~~~lo, hi], [("f",f), ("zc",zc)])

def xa (col : Nat → B) : Program B (Outputs B) := do
  let v := wires col 0 23
  let ord := wires col 23 9
  let (_, ge) ← sub 24 (v ++ [default]) (constant 8380417 24)
  let acc := ~~~ge
  let em ← andBit acc (~~~ord[8]!)
  let (nxt, _) ← add 9 ord [acc] default
  return ([], [("v",v), ("ord",ord), ("em",[em]), ("nxt",nxt)])

def sc (col : Nat → B) : Program B (Outputs B) := do
  let y := wires col 0 8
  let n := wires col 8 6
  let (u, _) ← add 8 (n ++ List.replicate 2 default) (constant 217 8) default
  let (_, le) ← sub 8 u y
  let done ← andBit (← andBit (← andBit n[0]! n[1]!) (← andBit n[2]! n[5]!))
    (← andBit (~~~n[3]!) (~~~n[4]!))
  let eff ← andBit le (~~~done)
  let (nxt, _) ← add 6 n [eff] default
  return ([], [("y",y), ("n",n), ("eff",[eff]), ("nxt",nxt)])

def heWords (a b c d : List B) : Program B (Outputs B) := do
  let (_, ab) ← sub 8 b a
  let (_, bc) ← sub 8 c b
  let (_, cd) ← sub 8 d c
  let (_, lim) ← sub 8 (constant 80 8) d
  return ([~~~ab, ~~~bc, ~~~cd, ~~~lim], [("e", a ++ b ++ c ++ d)])

def he (col : Nat → B) :=
  heWords (wires col 0 8) (wires col 8 8) (wires col 16 8) (wires col 24 8)

def eqc (xs ys : List B) : Program B B :=
  let eq := xs.zipWith (fun x y => ~~~(x ^^^ y)) ys
  eq.tail.foldlM andBit (eq.headD default)

def sb (col pub : Nat → B) : Program B (Outputs B) := do
  let j := wires col 0 8
  let sign := col 8
  let cj := wires col 9 2
  let cur := wires col 11 2
  let kb := wires pub 0 8
  let eqi := pub 8
  let eqj ← eqc j kb
  let update := fun (x : Nat) (newBit : B) => do
    let m ← andBit eqi (cur[x]! ^^^ cj[x]!)
    let mid := cur[x]! ^^^ m
    let g ← andBit eqj (mid ^^^ newBit)
    return mid ^^^ g
  let a ← update 0 (~~~sign)
  let b ← update 1 sign
  return ([eqj &&& (cur[0]! ^^^ cj[0]!), eqj &&& (cur[1]! ^^^ cj[1]!)],
    [("J",j), ("s",[sign]), ("cj",cj), ("cur",cur), ("nxt",[a,b]), ("kb",kb), ("eqi",[eqi])])

def hdWords (a b c d y py sb : List B) (nz : B) : Program B (Outputs B) := do
  let (_, ga) ← sub 8 sb a
  let (_, gb) ← sub 8 sb b
  let (_, gc) ← sub 8 sb c
  let (_, gd) ← sub 8 sb d
  let ea ← eqc a sb
  let eb ← eqc b sb
  let ec ← eqc c sb
  let nf ← andBit (← andBit (~~~ea) (~~~eb)) (~~~ec)
  let active := ~~~gd
  let an ← andBit active nf
  let (_, ge) ← sub 8 py y
  let previous ← andBit nz ge
  return ((an &&& previous) :: y.map (gd &&& ·),
    [("e", a ++ b ++ c ++ d), ("y", y), ("py", py), ("sb", sb), ("nz", [nz]),
     ("active", [active]), ("poly", [ga ^^^ gb ^^^ gc, gb])])

def hd (col pub : Nat → B) :=
  hdWords (wires col 0 8) (wires col 8 8) (wires col 16 8) (wires col 24 8)
    (wires col 32 8) (wires col 40 8) (wires pub 0 8) (pub 8)

end Gates
end MldsaGkr.Rows
