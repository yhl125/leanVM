module

public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace MLDSA.Spec

/- FIPS 204 Table 1. The polynomial ring and t₁ scaling are common. -/
def q : Nat := 8380417
def n : Nat := 256
def d : Nat := 13

-- Keep the global instance and simplification tables unchanged.
set_option genSizeOf false in
set_option genInjectivity false in
structure Params where
  k : Nat
  l : Nat
  η : Nat
  τ : Nat
  γ₁ : Nat
  γ₂ : Nat
  ω : Nat
  lambda : Nat

@[match_pattern] def p44 : Params := ⟨4, 4, 2, 39, 131072, 95232, 80, 128⟩
def p65 : Params := ⟨6, 5, 4, 49, 524288, 261888, 55, 192⟩
def p87 : Params := ⟨8, 7, 2, 60, 524288, 261888, 75, 256⟩

def Params.β (p : Params) := p.η * p.τ
def Params.m (p : Params) := (q - 1)/(2*p.γ₂)

/-- Table 1 membership and the arithmetic conditions used by sampling, rounding
    and byte encoding. Only the three listed rows are standard instances. -/
def Params.Admissible (p : Params) : Prop :=
  (p = p44 ∨ p = p65 ∨ p = p87) ∧
  0 < p.k ∧ p.k ≤ 256 ∧ 0 < p.l ∧ p.l ≤ 256 ∧
  0 < p.τ ∧ p.τ ≤ 64 ∧ p.ω < 256 ∧ p.lambda % 4 = 0 ∧
  p.β < p.γ₁ ∧ 2*p.γ₁ < q ∧ 0 < p.γ₂ ∧ p.m > 1 ∧
  p.m * (2*p.γ₂) = q - 1

theorem admissible44 : p44.Admissible := ⟨.inl rfl, by decide +kernel⟩
theorem admissible65 : p65.Admissible := ⟨.inr (.inl rfl), by decide +kernel⟩
theorem admissible87 : p87.Admissible := ⟨.inr (.inr rfl), by decide +kernel⟩

-- The original unfolded forms are used by proofs that simplify a single layer.
def k : Nat := 4
def l : Nat := 4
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
abbrev Params.Matrix (p : Params) := Vector (Vector Rq p.l) p.k
abbrev Params.Hint (p : Params) := Vector (Vector Bool n) p.k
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
def Params.matVec (p : Params) (a : p.Matrix) (z : PolyVec p.l) : PolyVec p.k :=
  a.map fun row => (List.range p.l).foldl (fun acc j => rqAdd acc (rqMul row[j]! z[j]!))
    (Vector.replicate n 0)

def matVec (a : Matrix) (z : PolyVec l) : PolyVec k :=
  p44.matVec a z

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

theorem k_eq_p44 : k = p44.k := rfl
theorem l_eq_p44 : l = p44.l := rfl
theorem τ_eq_p44 : τ = p44.τ := rfl
theorem β_eq_p44 : β = p44.β := rfl
theorem γ₁_eq_p44 : γ₁ = p44.γ₁ := rfl
theorem γ₂_eq_p44 : γ₂ = p44.γ₂ := rfl
theorem ω_eq_p44 : ω = p44.ω := rfl
theorem lambda_eq_p44 : lambda = p44.lambda := rfl
theorem m_eq_p44 : m = p44.m := rfl
theorem Matrix_eq_p44 : Matrix = p44.Matrix := rfl
theorem Hint_eq_p44 : Hint = p44.Hint := rfl
theorem matVec_eq_p44 : matVec = p44.matVec := rfl

end MLDSA.Spec
