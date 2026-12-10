module

public import MLDSA.Spec.Bytes
public import Clean.Specs.Keccak256

@[expose] public section

namespace MLDSA.Spec

/-- FIPS 202 §3.1.2: lane x+5*y contains bits A[x,y,0..63]. -/
abbrev KeccakState := Vector UInt64 25

/-- FIPS 202 Algorithm 7, steps 1–4: KECCAK-f[1600].
    Reuse the reference Clean permutation; its lanes use 5*x+y, ours x+5*y. -/
def keccakF1600 (a : KeccakState) : KeccakState :=
  let transposed : Vector Nat 25 := Vector.ofFn fun i =>
    a[i.val/5+5*(i.val%5)]!.toNat
  let out := Specs.Keccak256.keccakPermutation transposed
  Vector.ofFn fun i => UInt64.ofNat out[5*(i.val%5)+i.val/5]!

/-- FIPS 202 Algorithm 8, steps 5–10: squeezing state, byte rate and position. -/
structure ShakeStream where
  state : KeccakState
  rate : Nat
  pos : Nat := 0
  deriving Inhabited

/-- FIPS 202 Algorithm 8 steps 1–6, Algorithm 9 steps 1–2, §6.2:
    absorb M||1111 with pad10*1.
    This bit interface also handles non-byte-aligned ML-DSA messages. -/
def shakeInit (rate : Nat) (msg : Message) : ShakeStream := Id.run do
  let r := 8*rate
  let pre := msg ++ #[true, true, true, true, true]
  let padded := pre ++ Array.replicate ((r-(pre.size+1)%r)%r) false ++ #[true]
  let mut a : KeccakState := Vector.replicate 25 0
  for block in [:padded.size/r] do
    for i in [:r] do
      if padded[block*r+i]! then
        a := a.set! (i/64) (a[i/64]! ^^^ ((1 : UInt64) <<< UInt64.ofNat (i%64)))
    a := keccakF1600 a
  return ⟨a, rate, 0⟩

/-- FIPS 202 Algorithm 8, steps 8–10, one more output byte. -/
def ShakeStream.next (s : ShakeStream) : UInt8 × ShakeStream :=
  let s := if s.pos == s.rate then { s with state := keccakF1600 s.state, pos := 0 } else s
  let b := (s.state[s.pos/8]! >>> UInt64.ofNat (8*(s.pos%8))).toUInt8
  (b, {s with pos := s.pos+1})

/-- FIPS 202 Algorithm 8, steps 7–10, advancing the XOF rather than restarting it. -/
def ShakeStream.squeeze (s : ShakeStream) (len : Nat) : Bytes × ShakeStream := Id.run do
  let mut s := s
  let mut out := ByteArray.empty
  for _ in [:len] do
    let (b, next) := s.next
    out := out.push b
    s := next
  return (out, s)

/-- FIPS 204 §3.7 G; FIPS 202 §6.2, Algorithm 8 steps 1–10: SHAKE128.
    Output length is in bytes. -/
def SHAKE128Bits (msg : Message) (len : Nat) : Bytes :=
  ((shakeInit 168 msg).squeeze len).1

/-- FIPS 204 §3.7 H; FIPS 202 §6.2, Algorithm 8 steps 1–10: SHAKE256.
    Output length is in bytes. -/
def SHAKE256Bits (msg : Message) (len : Nat) : Bytes :=
  ((shakeInit 136 msg).squeeze len).1

/-- FIPS 204 §3.7 G; FIPS 202 §6.2, Algorithm 8 steps 1–10, byte input. -/
def SHAKE128 (msg : Bytes) (len : Nat) : Bytes := SHAKE128Bits (BytesToBits msg) len

/-- FIPS 204 §3.7 H; FIPS 202 §6.2, Algorithm 8 steps 1–10, byte input. -/
def SHAKE256 (msg : Bytes) (len : Nat) : Bytes := SHAKE256Bits (BytesToBits msg) len

end MLDSA.Spec
