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

/- Table 2 and Algorithms 22–28. Offsets are byte offsets in the signature. -/
def t1Mask : Nat := 2^(bitlen (q - 1)-d)-1
def t1Bytes : Nat := n/8 * bitlen t1Mask
def Params.pkBytes (p : Params) := 32 + p.k*t1Bytes
def Params.skBytes (p : Params) := 128 + n/8*((p.k+p.l)*bitlen (2*p.η) + p.k*d)
def Params.zMask (p : Params) := 2*p.γ₁-1
def Params.zBits (p : Params) := bitlen p.zMask
def Params.zBytes (p : Params) := n/8 * p.zBits
def Params.wMax (p : Params) := p.m-1
def Params.wBits (p : Params) := bitlen p.wMax
def Params.w1Bytes (p : Params) := p.k*(n/8)*p.wBits
def Params.challengeBytes (p : Params) := p.lambda/4
def Params.hintOffset (p : Params) := p.challengeBytes + p.l*p.zBytes
def Params.endpointOffset (p : Params) := p.hintOffset + p.ω
def Params.sigBytes (p : Params) := p.endpointOffset + p.k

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

/-- FIPS 204 Algorithm 23, lines 1–5; §3.6.2 requires exactly 1312 bytes. -/
def pkDecode (pk : PublicKey) : Option (Bytes × IntPolyVec k) := do
  if pk.size != 32+k*320 then return ← none
  let fields : Vector Bytes k := Vector.ofFn fun i =>
    pk.extract (32+320*i.val) (32+320*(i.val+1))
  let t1 ← fields.mapM fun v => SimpleBitUnpack v 1023
  return (pk.extract 0 32, t1)

/-- FIPS 204 Algorithm 23, lines 1–5; §3.6.2 requires exactly the Table 2 length. -/
def Params.pkDecode (p : Params) (pk : PublicKey) : Option (Bytes × IntPolyVec p.k) := do
  if pk.size != p.pkBytes then return ← none
  let fields : Vector Bytes p.k := Vector.ofFn fun i =>
    pk.extract (32+t1Bytes*i.val) (32+t1Bytes*(i.val+1))
  let t1 ← fields.mapM fun v => SimpleBitUnpack v t1Mask
  return (pk.extract 0 32, t1)

/-- FIPS 204 Algorithm 27, lines 1–6; §3.6.2 requires exactly 2420 bytes. -/
def sigDecode (sig : Signature) : Option (Bytes × IntPolyVec l × Hint) := do
  if sig.size != lambda/4+l*576+ω+k then return ← none
  let fields : Vector Bytes l := Vector.ofFn fun i =>
    sig.extract (lambda/4+576*i.val) (lambda/4+576*(i.val+1))
  let z ← fields.mapM fun v => BitUnpack v (γ₁-1) γ₁
  let h ← HintBitUnpack (sig.extract (lambda/4+l*576) sig.size)
  return (sig.extract 0 (lambda/4), z, h)

/-- FIPS 204 Algorithm 27, lines 1–6; §3.6.2 requires exactly the Table 2 length. -/
def Params.sigDecode (p : Params) (sig : Signature) : Option (Bytes × IntPolyVec p.l × p.Hint) := do
  if sig.size != p.sigBytes then return ← none
  let fields : Vector Bytes p.l := Vector.ofFn fun i =>
    sig.extract (p.challengeBytes+p.zBytes*i.val) (p.challengeBytes+p.zBytes*(i.val+1))
  let z ← fields.mapM fun v => BitUnpack v (p.γ₁-1) p.γ₁
  let h ← p.HintBitUnpack (sig.extract p.hintOffset sig.size)
  return (sig.extract 0 p.challengeBytes, z, h)

/-- FIPS 204 Algorithm 28, lines 1–5; six bits per ML-DSA-44 coefficient. -/
def w1Encode (w1 : IntPolyVec k) : Bytes :=
  w1.foldl (fun acc w => acc ++ SimpleBitPack w (m-1)) ByteArray.empty

/-- FIPS 204 Algorithm 28, lines 1–5; bitlen(m-1) bits per coefficient. -/
def Params.w1Encode (p : Params) (w1 : IntPolyVec p.k) : Bytes :=
  w1.foldl (fun acc w => acc ++ SimpleBitPack w p.wMax) ByteArray.empty

theorem HintBitUnpack_eq_p44 : HintBitUnpack = p44.HintBitUnpack := rfl
theorem pkDecode_eq_p44 : pkDecode = p44.pkDecode := rfl
theorem sigDecode_eq_p44 : sigDecode = p44.sigDecode := by
  unfold sigDecode Params.sigDecode
  rw [← HintBitUnpack_eq_p44]
  rfl
theorem w1Encode_eq_p44 : w1Encode = p44.w1Encode := rfl

end MLDSA.Spec
