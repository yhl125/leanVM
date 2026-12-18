import MldsaGkr.Bridge.MatrixBinding
import MldsaGkr.Bridge.BallChoices.Product
import MldsaGkr.Bridge.CommittedHint

namespace MldsaGkr.Bridge.PhysicalProducts
open Records MatrixBinding MLDSA.Lemmas.ZEncoding

inductive Table where | xa | sc | hd | ah | sj | rd
  deriving Repr, DecidableEq

def Table.size : Table → Nat
  | .xa => 8192 | .sc => 512 | .hd => 128 | .ah => 4096 | .sj => 64 | .rd => 1024

def Table.mask : Table → Nat → Bool
  | .xa, u => u % 512 < 336
  | .sc, u => u < 264
  | .hd, u => u < 80
  | .sj, u => u < 39
  | _, _ => true

/-- Coefficients in the polynomial basis of K, in increasing degree. -/
def encode (v rank stream kind pos : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (v + 2^23*rank + 2^32*stream + 2^36*kind + 2^40*pos)

theorem encode_nat {p v r s t : Nat} (i : Fin (2^p)) (cap : 2^p ≤ 2^24)
    (hv : v < 2^23) (hr : r < 512) (hs : s < 16) (ht : t < 16) :
    (encode v r s t i.val).toNat = v + 2^23*r + 2^32*s + 2^36*t + 2^40*(i.val%2^24) := by
  have hi := Nat.lt_of_lt_of_le i.isLt cap
  rw [Nat.mod_eq_of_lt hi]
  exact Nat.mod_eq_of_lt (by lia)

/-- A native affine form with consecutive taps and a broadcast constant. -/
def parity (c : Nat → Bool) (base width : Nat) (constant : Bool) :=
  (List.range width).foldl (fun x b => x ^^ c (base+b)) constant

def hdPoly (c : Nat → Bool) :=
  (parity c 48 24 true).toNat + 2*(parity c 56 8 true).toNat

variable {p : Nat} (g : Stack (2^p)) (i : Fin (2^p))

def xaBit (u b : Nat) := MatrixRows.plane g i (786432 + 8192*b + u)
def ahBit (u b : Nat) := MatrixRows.plane g i (1327104 + 4096*b + u)

/-- HintDecode columns 0..31 view HintEnds row zero. The remaining columns belong to HintDecode. -/
def hdBit (u b : Nat) :=
  if b < 32 then CommittedHint.heCol g i b
  else MatrixRows.plane g i (2742528 + 128*(b-32) + u)

/-- At a Boolean row, none contributes the constant factor one. A present
    word contributes the monic linear factor with that constant coefficient. -/
def emit (t : Table) (u : Nat) : Option (BitVec 64) :=
  if t.mask u then
    match t with
    | .xa =>
      let c := xaBit g i u
      if c 55 then some (encode (bitValue c 23) (bitValue (fun b => c (23+b)) 8)
        (u/512) 1 i.val) else none
    | .sc =>
      let c := BallChoices.scCol (wordView g) i u
      if c 34 then some (encode (bitValue c 8) (bitValue (fun b => c (8+b)) 6) 0 2 i.val) else none
    | .hd =>
      let c := hdBit g i u
      if parity c 72 8 false then
        some (encode (bitValue (fun b => c (32+b)) 8) (hdPoly c) 0 3 i.val) else none
    | .ah => some (encode (bitValue (ahBit g i u) 23) (u%256) (u/256) 1 i.val)
    | .sj => some (encode (BallChoices.sjIndex (wordView g) i u) u 0 2 i.val)
    | .rd =>
      if MatrixRows.plane g i (1447936 + 1024*23 + u) then
        some (encode (u%256) (u/256) 0 3 i.val) else none
  else none

def words (t : Table) : Multiset (BitVec 64) :=
  ↑((List.finRange (2^p)).flatMap fun pos =>
    (List.range t.size).filterMap (emit g pos t))

end MldsaGkr.Bridge.PhysicalProducts
