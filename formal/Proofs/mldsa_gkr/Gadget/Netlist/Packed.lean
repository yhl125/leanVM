module

public import Gadget.Netlist.Zero

@[expose] public section
namespace Gadget.Netlist

/-- Little-endian base-16384 indices. Each list is prefixed by its six-bit length. -/
def tapDigits : Nat → Nat → Form
  | 0, _ => []
  | n+1, v => v % 16384 :: tapDigits n (v / 16384)

def popForm (v : Nat) : Form × Nat :=
  let n := v % 64
  (tapDigits n (v / 64), v >>> (6 + 14*n))

def unpackGate (v : Nat) : Gate :=
  let (x, v) := popForm v
  let (y, v) := popForm v
  let (z, v) := popForm v
  ⟨x, y, z, if v = 0 then none else some ((v-1)/32, (v-1)%32)⟩

def unpackAdder (v : Nat) : Adder :=
  let (x, r) := popForm (v / 64)
  let (y, r) := popForm r
  let (z, r) := popForm r
  let (s, r) := popForm r
  ⟨2^(v % 64), x, y, z, s, (popForm r).1⟩

end Gadget.Netlist
