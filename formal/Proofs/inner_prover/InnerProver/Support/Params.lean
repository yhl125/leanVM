module

public import MLDSA.Spec.Encoding
public import MLDSA.Spec.Rounding

@[expose] public section
namespace MLDSA.Spec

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

abbrev Params.Hint (p : Params) := Vector (Vector Bool n) p.k

/-- FIPS 204 Algorithm 21, lines 1–20, including all malformed-input checks. -/
def Params.HintBitUnpack (p : Params) (y : Bytes) : Option p.Hint := do
  if y.size != p.ω+p.k then return ← none
  let mut h : p.Hint := Vector.replicate p.k (Vector.replicate n false)
  let mut index := 0
  for i in [:p.k] do
    let last := y[p.ω+i]!.toNat
    if last < index || last > p.ω then return ← none
    let first := index
    for j in [first:last] do
      if j > first && y[j-1]!.toNat ≥ y[j]!.toNat then return ← none
      h := h.set! i ((h[i]!).set! y[j]!.toNat true)
      index := index+1
  for i in [index:p.ω] do
    if y[i]! != 0 then return ← none
  return h

theorem HintBitUnpack_eq_p44 : HintBitUnpack = p44.HintBitUnpack := rfl

/-- FIPS 204 Algorithm 36, lines 1–8, including the q - 1 corner case. -/
def Params.Decompose (p : Params) (r : Zq) : Int × Int :=
  let rp : Int := r.val
  let r0 := centeredMod rp (2*p.γ₂)
  if rp-r0 = q - 1 then (0, r0-1)
  else ((rp-r0)/(2*p.γ₂), r0)

/-- FIPS 204 Algorithm 40, lines 1–5; subtraction is integer subtraction. -/
def Params.UseHint (p : Params) (h : Bool) (r : Zq) : Int :=
  let (r1, r0) := p.Decompose r
  if h then
    if r0 > 0 then (r1+1) % (p.m : Int) else (r1-1) % (p.m : Int)
  else r1

theorem Decompose_eq_p44 : Decompose = p44.Decompose := rfl
theorem UseHint_eq_p44 : UseHint = p44.UseHint := rfl

end MLDSA.Spec
