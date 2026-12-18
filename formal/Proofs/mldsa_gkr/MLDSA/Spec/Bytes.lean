module

public import Std

@[expose] public section

namespace MLDSA.Spec

/-- FIPS 204 §2.3: byte strings; lengths are checked at decoding boundaries. -/
abbrev Bytes := ByteArray
abbrev PublicKey := Bytes
abbrev Signature := Bytes
abbrev Context := Bytes
/-- FIPS 204 Algorithms 3 and 8: messages may have any number of bits. -/
abbrev Message := Array Bool

/-- FIPS 204 Algorithm 9, lines 1–6, least significant bit first. -/
def IntegerToBits (x α : Nat) : Message :=
  (Array.range α).map fun i => x.testBit i

/-- FIPS 204 Algorithm 10, lines 1–5. -/
def BitsToInteger (y : Message) : Nat := Id.run do
  let mut x := 0
  for i in [:y.size] do
    if y[i]! then x := x + 2^i
  return x

/-- FIPS 204 Algorithm 11, lines 1–6, little-endian bytes. -/
def IntegerToBytes (x α : Nat) : Bytes :=
  ⟨(Array.range α).map fun i => UInt8.ofNat (x / 256^i % 256)⟩

/-- FIPS 204 Algorithm 12, lines 1–5 (zero pads a final short byte). -/
def BitsToBytes (y : Message) : Bytes :=
  ⟨(Array.range ((y.size + 7) / 8)).map fun i =>
    UInt8.ofNat (BitsToInteger (y.extract (8*i) (min (8*i+8) y.size)))⟩

/-- FIPS 204 Algorithm 13, lines 1–8. -/
def BytesToBits (z : Bytes) : Message :=
  (Array.range (8*z.size)).map fun i => z[i/8]!.toNat.testBit (i%8)

end MLDSA.Spec
