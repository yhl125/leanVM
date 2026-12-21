module

public import MLDSA.Spec.SHAKE
public import MLDSA.Spec.Ring

@[expose] public section

namespace MLDSA.Spec

/-- FIPS 204 Algorithm 14, lines 1–8. -/
def CoeffFromThreeBytes (b0 b1 b2 : UInt8) : Option Zq :=
  let z := b0.toNat + 256*b1.toNat + 65536*(b2.toNat%128)
  if z < q then some (z : Zq) else none

/-- FIPS 204 Algorithm 30, lines 4–10, unbounded rejection loop.
    No artificial XOF limit or fallback coefficient is introduced. -/
def rejectionSample (s : ShakeStream) (acc : Array Zq) : Array Zq :=
  if acc.size ≥ n then acc else
    let (b0, s) := s.next
    let (b1, s) := s.next
    let (b2, s) := s.next
    match CoeffFromThreeBytes b0 b1 b2 with
    | none => rejectionSample s acc
    | some a => rejectionSample s (acc.push a)
partial_fixpoint

/-- FIPS 204 Algorithm 30, lines 1–11: samples in the standard's evaluation order. -/
def RejNTTPoly (seed : Bytes) : Vector Zq n :=
  let a := rejectionSample (shakeInit 168 (BytesToBits seed)) #[]
  Vector.ofFn fun i => a[i.val]!

/-- FIPS 204 Algorithm 43, lines 1–7. -/
def BitRev8 (x : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc + (if x.testBit i then 2^(7-i) else 0)) 0

/-- FIPS 204 §2.5, Equation (2.1): powers of the inverse 512th root ζ=1753. -/
def inverseRootPowers : Vector Zq 512 :=
  Vector.ofFn fun i => (1753 : Zq)^((512-i.val)%512)

/-- FIPS 204 §2.5, Equation (2.1): coefficient reconstruction by the direct
    inverse evaluation formula, 256^-1 Σ_j a[j] ζ^(-(2 BitRev8(j)+1)t).
    This is not a butterfly NTT; the resulting polynomial is in coefficient form. -/
def coefficientsFromSamples (a : Vector Zq n) : Rq :=
  Vector.ofFn fun t => (8347681 : Zq) *
    (List.range n).foldl (fun acc j =>
      acc + a[j]! * inverseRootPowers[((2*BitRev8 j+1)*t.val)%512]!) 0

/-- FIPS 204 Algorithm 32, lines 1–7, represented in R_q via §2.5 Equation (2.1).
    The column byte precedes the row byte in the seed. -/
def ExpandA (ρ : Bytes) : Matrix :=
  Vector.ofFn fun r => Vector.ofFn fun s =>
    coefficientsFromSamples (RejNTTPoly (ρ ++ IntegerToBytes s.val 1 ++ IntegerToBytes r.val 1))

/-- FIPS 204 Algorithm 32, lines 1–7, represented in R_q via §2.5 Equation (2.1).
    The column byte precedes the row byte in the seed. -/
def Params.ExpandA (p : Params) (ρ : Bytes) : p.Matrix :=
  Vector.ofFn fun r => Vector.ofFn fun s =>
    coefficientsFromSamples (RejNTTPoly (ρ ++ IntegerToBytes s.val 1 ++ IntegerToBytes r.val 1))

/-- FIPS 204 Algorithm 29, lines 7–10: sample until j≤i, retaining XOF position. -/
def sampleIndex (s : ShakeStream) (i : Nat) : Nat × ShakeStream :=
  let (j, s) := s.next
  if j.toNat ≤ i then (j.toNat, s) else sampleIndex s i
partial_fixpoint

/-- FIPS 204 Algorithm 29, lines 1–14; τ=39; signs use the low bits first. -/
def SampleInBall (ρ : Bytes) : IntPoly := Id.run do
  let (signs, initial) := (shakeInit 136 (BytesToBits ρ)).squeeze 8
  let bits := BytesToBits signs
  let mut s := initial
  let mut c : IntPoly := Vector.replicate n 0
  for i in [n-τ:n] do
    let (j, next) := sampleIndex s i
    s := next
    c := c.set! i c[j]!
    c := c.set! j (if bits[i+τ-n]! then -1 else 1)
  return c

/-- FIPS 204 Algorithm 29, lines 1–14; signs use the low bits first. -/
def Params.SampleInBall (p : Params) (ρ : Bytes) : IntPoly := Id.run do
  let (signs, initial) := (shakeInit 136 (BytesToBits ρ)).squeeze 8
  let bits := BytesToBits signs
  let mut s := initial
  let mut c : IntPoly := Vector.replicate n 0
  for i in [n-p.τ:n] do
    let (j, next) := sampleIndex s i
    s := next
    c := c.set! i c[j]!
    c := c.set! j (if bits[i+p.τ-n]! then -1 else 1)
  return c

theorem ExpandA_eq_p44 : ExpandA = p44.ExpandA := rfl
theorem SampleInBall_eq_p44 : SampleInBall = p44.SampleInBall := rfl

end MLDSA.Spec
