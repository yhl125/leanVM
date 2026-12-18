import MldsaGkr.Bridge.ConstraintWiring.Rows

namespace MldsaGkr.Bridge.ConstraintWiring
open MldsaGkr.Rows Records MatrixRows

inductive WireSource where
  | zero
  | bit (offset : Nat)
  | portBit (table : Table) (row : Nat) (name : String) (bit : Nat)
  deriving Repr

def WireSource.read {P : Nat} (g : Stack P) (i : Fin P) : WireSource → Bool
  | .zero => false
  | .bit a => plane g i a
  | .portBit t r name b =>
    let c := rowCol g i t r
    (port name ((template t c (publicBit t r)).read c t.primary).2)[b]!

def iw (t l : Nat) := t + 128*l
def term (e l : Nat) := let s := 25*e+l; iw (s/14) (50+s%14)

/-- Split the local equality-weight index into a row and its low bit index.
    HintIndex banks y and py at rows s and 128+s respectively. -/
inductive Family where
  | responseBits | highBits | matrixCandidate | matrixCounter | challengeByte | challengeCounter | signBit | challengeRecurrence | hintIndex | hintEndpoint | messagePrefix
  deriving DecidableEq, Repr

def Family.active : Family → Nat → Nat → Prop
  | .responseBits, r, b => r < 1024 ∧ b < 18
  | .highBits, r, b => r < 1024 ∧ b < 6
  | .matrixCandidate, r, b => r < 8192 ∧ r%512 < 336 ∧ b < 23
  | .matrixCounter, r, b => r < 8192 ∧ b < 9
  | .challengeByte, r, b => r < 264 ∧ b < 8
  | .challengeCounter, r, b => r < 512 ∧ b < 6
  | .signBit, r, b => r < 39 ∧ b = 0
  | .challengeRecurrence, r, b => r < 40*256 ∧ b < 2
  | .hintIndex, r, b => r < 256 ∧ r%128 < 80 ∧ b < 8
  | .hintEndpoint, r, b => r < 4 ∧ b < 8
  | .messagePrefix, r, b => r < 320 ∧ b = 0

instance (f : Family) (r b : Nat) : Decidable (f.active r b) := by
  cases f <;> unfold Family.active <;> infer_instance

/-- (destination, source) in the local physical stack before interleaving.
    Primary ports are single columns. Derived ports follow the committed gates. -/
def Family.pins (f : Family) (r b : Nat) : WireSource × WireSource :=
  let cell t c := WireSource.bit (columnOffset t r c)
  match f with
  | .responseBits => (cell .zd b, .bit (524288 + (256+18*r+b)))
  | .highBits => (.bit (1318912 + (6*r+b)), .portBit .rd r "digit" b)
  | .matrixCandidate =>
    let s := r/512
    let u := r%512
    let q := 24*(u%56)+b
    let w := if u/56 < 5 then iw (8*s+u/56+1) (q/64) else term s (q/64)
    (cell .xa b, .bit (64*w+q%64))
  | .matrixCounter => (cell .xa (23+b), if r%512 = 0 then .zero else .portBit .xa (r-1) "nxt" b)
  | .challengeByte =>
    let w := if r < 128 then iw 79 ((8+r)/8) else term 19 ((r-128)/8)
    let byte := if r < 128 then (8+r)%8 else (r-128)%8
    (cell .sc b, .bit (64*w+(8*byte+b)))
  | .challengeCounter => (cell .sc (8+b), if r = 0 then .zero else .portBit .sc (r-1) "nxt" b)
  | .signBit => (cell .sj 8, .bit (64*iw 79 0+r))
  | .challengeRecurrence => (cell .sb (11+b), if r < 256 then .zero else .portBit .sb (r-256) "nxt" b)
  | .hintIndex =>
    if r < 128 then (cell .hd (32+b), .bit (524288 + (8*(2336+r)+b)))
    else (.bit (columnOffset .hd (r-128) (40+b)),
          if r = 128 then .zero else .bit (columnOffset .hd (r-129) (32+b)))
  | .hintEndpoint => (.bit (columnOffset .he 0 (8*r+b)), .bit (524288 + (8*(2416+r)+b)))
  | .messagePrefix => (.bit (1783296+r), if 16 ≤ r ∧ r < 272 then .bit (2396160+(r-16)) else .zero)

def Equations {P : Nat} (g : Stack P) (i : Fin P) (f : Family) : Prop :=
  ∀ r b, f.active r b → (f.pins r b).1.read g i = (f.pins r b).2.read g i

end MldsaGkr.Bridge.ConstraintWiring
