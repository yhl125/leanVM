module

public import MLDSA.Spec.Bytes
public import MLDSA.Spec.Ring

@[expose] public section

namespace MLDSA.Spec

/-- FIPS 204 §2.3, Algorithm 18 line 1: positive bit length; extended by bitlen(0)=0. -/
def bitlen (b : Nat) : Nat := if b = 0 then 0 else b.log2+1

/-- FIPS 204 Algorithm 16, lines 1–5; input coefficients must lie in [0,b]. -/
def SimpleBitPack (w : IntPoly) (b : Nat) : Bytes :=
  BitsToBytes (w.toArray.flatMap fun x => IntegerToBits x.toNat (bitlen b))

/-- FIPS 204 Algorithm 18, lines 1–6; only the stated byte length is checked.
    For general b, decoded coefficients may exceed b, as specified by FIPS. -/
def SimpleBitUnpack (v : Bytes) (b : Nat) : Option IntPoly := do
  let c := bitlen b
  if v.size != 32*c then none else
    let z := BytesToBits v
    some (Vector.ofFn fun i =>
      Int.ofNat (BitsToInteger (z.extract (i.val*c) ((i.val+1)*c))))

/-- FIPS 204 Algorithm 19, lines 1–6, with the same length guard as Algorithm 18. -/
def BitUnpack (v : Bytes) (a b : Nat) : Option IntPoly := do
  let w ← SimpleBitUnpack v (a+b)
  return w.map fun x => (b : Int)-x

/-- FIPS 204 Algorithm 21, lines 1–20, including all malformed-input checks. -/
def HintBitUnpack (y : Bytes) : Option Hint := do
  if y.size != ω+k then return ← none
  let mut h : Hint := Vector.replicate k (Vector.replicate n false)
  let mut index := 0
  for i in [:k] do
    let last := y[ω+i]!.toNat
    if last < index || last > ω then return ← none
    let first := index
    for j in [first:last] do
      if j > first && y[j-1]!.toNat ≥ y[j]!.toNat then return ← none
      h := h.set! i ((h[i]!).set! y[j]!.toNat true)
      index := index+1
  for i in [index:ω] do
    if y[i]! != 0 then return ← none
  return h

/-- FIPS 204 Algorithm 23, lines 1–5; §3.6.2 requires exactly 1312 bytes. -/
def pkDecode (pk : PublicKey) : Option (Bytes × IntPolyVec k) := do
  if pk.size != 32+k*320 then return ← none
  let fields : Vector Bytes k := Vector.ofFn fun i =>
    pk.extract (32+320*i.val) (32+320*(i.val+1))
  let t1 ← fields.mapM fun v => SimpleBitUnpack v 1023
  return (pk.extract 0 32, t1)

/-- FIPS 204 Algorithm 27, lines 1–6; §3.6.2 requires exactly 2420 bytes. -/
def sigDecode (sig : Signature) : Option (Bytes × IntPolyVec l × Hint) := do
  if sig.size != lambda/4+l*576+ω+k then return ← none
  let fields : Vector Bytes l := Vector.ofFn fun i =>
    sig.extract (lambda/4+576*i.val) (lambda/4+576*(i.val+1))
  let z ← fields.mapM fun v => BitUnpack v (γ₁-1) γ₁
  let h ← HintBitUnpack (sig.extract (lambda/4+l*576) sig.size)
  return (sig.extract 0 (lambda/4), z, h)

/-- FIPS 204 Algorithm 28, lines 1–5; six bits per ML-DSA-44 coefficient. -/
def w1Encode (w1 : IntPolyVec k) : Bytes :=
  w1.foldl (fun acc w => acc ++ SimpleBitPack w (m-1)) ByteArray.empty

end MLDSA.Spec
