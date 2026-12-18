module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace MLDSA.Spec

/- FIPS 204 Table 1, ML-DSA-44 column. -/
def q : Nat := 8380417
def n : Nat := 256
def k : Nat := 4
def l : Nat := 4
def d : Nat := 13
def τ : Nat := 39
def β : Nat := 78
def γ₁ : Nat := 131072
def γ₂ : Nat := 95232
def ω : Nat := 80
def lambda : Nat := 128
def m : Nat := (q - 1)/(2*γ₂)

/-- FIPS 204 §2.3, §2.4.1: canonical residues modulo q. -/
abbrev Zq := ZMod q
/-- FIPS 204 §2.4.1: coefficient normal forms for Z_q[X]/(X^256+1). -/
abbrev Rq := Vector Zq n
/-- FIPS 204 §2.4.1: integer coefficient polynomials of degree <256. -/
abbrev IntPoly := Vector Int n
abbrev PolyVec (s : Nat) := Vector Rq s
abbrev IntPolyVec (s : Nat) := Vector IntPoly s
abbrev Matrix := Vector (Vector Rq l) k
abbrev Hint := Vector (Vector Bool n) k

/-- FIPS 204 §2.4.1: reduce integer coefficients modulo q. -/
def toRq (a : IntPoly) : Rq := a.map fun (x : Int) => (x : Zq)

/-- FIPS 204 §2.4.1: addition in the coefficient representation. -/
def rqAdd (a b : Rq) : Rq := a.zipWith (· + ·) b

/-- FIPS 204 §2.4.1: subtraction in the coefficient representation. -/
def rqSub (a b : Rq) : Rq := a.zipWith (· - ·) b

/-- FIPS 204 §2.4.1, Algorithm 8 line 9: negacyclic convolution, X^256=-1. -/
def rqMul (a b : Rq) : Rq := Vector.ofFn fun t =>
  (List.range n).foldl (fun acc i =>
    if i ≤ t.val then acc + a[i]! * b[t.val-i]!
    else acc - a[i]! * b[n+t.val-i]!) 0

/-- FIPS 204 Algorithm 8 line 9: multiply every coefficient by 2^d. -/
def scaleT1 (a : IntPoly) : Rq := a.map fun (x : Int) => ((x * (2^d : Nat)) : Zq)

/-- FIPS 204 §2.4.2, Algorithm 8 line 9: matrix-vector product in R_q. -/
def matVec (a : Matrix) (z : PolyVec l) : PolyVec k :=
  a.map fun row => (List.range l).foldl (fun acc j => rqAdd acc (rqMul row[j]! z[j]!))
    (Vector.replicate n 0)

/-- FIPS 204 §2.3: mod±α has range -α/2 < r ≤ α/2 (positive even tie). -/
def centeredMod (r α : Int) : Int :=
  let s := r % α
  if 2*s > α then s-α else s

/-- FIPS 204 §2.3: centred representative of a residue modulo q. -/
def centered (r : Zq) : Int := centeredMod r.val q

/-- FIPS 204 §2.3, Algorithm 8 line 13: centred coefficient infinity norm. -/
def infinityNorm (a : Rq) : Nat :=
  a.foldl (fun acc r => max acc (centered r).natAbs) 0

/-- FIPS 204 §2.3, Algorithm 8 line 13: maximum over all vector coefficients. -/
def vectorInfinityNorm {s : Nat} (a : PolyVec s) : Nat :=
  a.foldl (fun acc p => max acc (infinityNorm p)) 0

end MLDSA.Spec
