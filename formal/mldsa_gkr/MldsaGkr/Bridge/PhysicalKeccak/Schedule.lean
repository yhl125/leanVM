import MldsaGkr.Bridge.SamplerStreams
import MldsaGkr.Bridge.StatementLeaf
import MldsaGkr.Bridge.StatementHeap

namespace MldsaGkr.Bridge.PhysicalKeccak
open StatementTree MldsaGkr.PermutationSpec.Semantics MldsaGkr.PermutationSpec.Protocol.KeccakGkr
open SignatureHash (slot trBlock muBlock challengeBlock)

variable (n : Shape) (g : Records.Stack n.size)

abbrev stack := StatementHeap.stackWord n g
abbrev pos := StatementLeaf.position n

def readWord (i wd : Nat) : UInt64 := stack n g (i + 2^n.depth * wd)
def iw (t l : Nat) := t + 128*l
def tw (e l : Nat) := (25*e+l)/14 + 128*(50+(25*e+l)%14)

abbrev state (i : Fin n.size) (t : Nat) := SignatureHash.stateAt (stack n g) (pos n i) t

def group (t : Nat) := 2*(t/8) + t%8 - 6

def headSlot (h : Fin 22) :=
  if h.val < 16 then 8*h.val else slot (match h.val with
    | 16 => 0 | 17 => 10 | 18 => 11 | 19 => 18 | 20 => 20 | _ => 31)

/-- The Rust child selector reads the child modulo P and switches spare regions at P. -/
def child (c l : Nat) := readWord n g (c % n.size) (tw (if c < n.size then 21 else 20) l)

def block (i : Fin n.size) (t l : Nat) : UInt64 :=
  let s := t/8
  let k := t%8
  let b := group t
  let w := stack n g
  let j := pos n i
  if k < 6 then
    if k = 0 then SamplerStreams.headLane w j .pk (SamplerStreams.matrixTag s) 20 l else 0
  else if b < 10 then trBlock w j b l
  else if b = 10 then muBlock w j 0 l
  else if b < 18 then challengeBlock w j (b-11) l
  else if b = 18 then SamplerStreams.headLane w j .sig 31 16 l
  else if 20 ≤ b ∧ b ≤ 30 then StatementLeaf.block n w i (b-20) l
  else if b = 31 then
    if i.val = 0 then StatementHeap.blockWord 8
      (StatementHeap.headerWord n (fun a => readWord n g 1 (tw 21 a))) l
    else StatementHeap.blockWord 10
      (StatementHeap.nodeWord (child n g (2*i.val)) (child n g (2*i.val+1))) l
  else 0

/-- The right-hand side of the output item at (i,t,l), in physical stack words. -/
def wired (i : Fin n.size) (t l : Nat) : UInt64 :=
  let rd := readWord n g i.val
  let b := group t
  if t%8 < 6 then rd (if t%8 < 5 then iw (t+1) l else tw (t/8) l)
  else if b = 9 then rd (tw 16 l)
  else if b = 10 then rd (tw 17 l)
  else if b = 17 then rd (if l < 4 then 524288/64+l else tw 18 l)
  else if b = 19 then rd (tw 19 l)
  else if b = 30 then rd (tw 20 l)
  else if b = 31 then rd (tw 21 l)
  else if b = 18 then rd (iw (slot (b+1)) l)
  else rd (iw (slot (b+1)) l) ^^^ block n g i (slot (b+1)) l

def output (i : Fin n.size) (t : Nat) : KeccakState :=
  Vector.ofFn fun l => wired n g i t l.val

/-- restricted to the Keccak rows, PermutationHead and DigestLane on a single physical table. -/
structure Equations (D : Digest) : Prop where
  first : ∀ (i : Fin n.size) (t : Fin 128) (l : Fin 25),
    (state n g i t 1)[l.val] = (roundsFrom 0 12 (state n g i t 0))[l.val]
  second : ∀ (i : Fin n.size) (t : Fin 128) (l : Fin 25),
    (roundsFrom 12 12 (state n g i t 1))[l.val] = wired n g i t l.val
  permutationHead : ∀ (i : Fin n.size) (h : Fin 22) (l : Fin 25),
    readWord n g i.val (iw (headSlot h) l.val) = block n g i (headSlot h) l.val
  digestLane : ∀ l : Fin 4, readWord n g 0 (tw 21 l.val) = StatementHeap.packLE (fun j => D[8*l.val+j]!)

end MldsaGkr.Bridge.PhysicalKeccak
