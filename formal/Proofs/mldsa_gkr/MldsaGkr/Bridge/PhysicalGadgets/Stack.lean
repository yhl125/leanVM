import MldsaGkr.Bridge.BallCells
import MldsaGkr.Bridge.PhysicalGadgets.Response

namespace MldsaGkr.Bridge.PhysicalGadgets
open MldsaGkr.Lattice Records StageZero MLDSA.Lemmas.ZEncoding
open _root_.Gadget.Netlist (Bits decode)

variable {P : Nat} (g : Stack P) (i : Fin P)

def outputBase (m h b : Nat) := 1783808 + 256 * (23 * (8*m+h) + b)
def auxBase (m h b : Nat) := 2396416 + 128 * (26 * (8*m+h) + b)
def quotientBase (b : Nat) := 1421312 + 1024*b

/-- The virtual first layer uses the committed Response gates, Rounding residue,
    shifted key bits, or the two final SparseBall cell planes. -/
def initial (m : Fin 13) (t : Fin 256) (b : Nat) : Bool :=
  if hz : m.val < 4 then zdAffine (zdCol g i ⟨m.val, hz⟩ t) b
  else if hw : m.val < 8 then planeBit g i 1447936 b (rowAddr ⟨m.val-4, by lia⟩ t)
  else if ht : m.val < 12 then
    if b < 13 then false else pkBit g i ⟨m.val-8, by lia⟩ t (b-13)
  else BallCells.inputBit (BallCells.current g i 39 t) b

def stageBit (m : Fin 13) (s : Fin 9) (t : Fin 256) (b : Nat) : Bool :=
  if s.val = 0 then initial g i m t b
  else MatrixRows.plane g i (outputBase m.val (s.val-1) b + t.val)

def W (m : Fin 13) (s : Fin 9) (t : Fin 256) : ℤ := bitValue (stageBit g i m s t) 23

def auxBit (m : Fin 13) (h : Fin 8) (j : Fin 128) (b : Nat) :=
  MatrixRows.plane g i (auxBase m.val h.val b + j.val)

def kPrime (m : Fin 13) (h : Fin 8) (j : Fin 128) : ℤ := bitValue (auxBit g i m h j) 24
def flag (b : Nat) (m : Fin 13) (h : Fin 8) (j : Fin 128) : ℤ := (auxBit g i m h j b).toNat

def quotientBit (a : Fin 1024) (b : Nat) := MatrixRows.plane g i (quotientBase b + a.val)
def K (a : Fin 1024) : ℤ := bitValue (quotientBit g i a) 26

/-- Recover a position and its local slot from the interleaved instance number. -/
def atInstance {α : Type} [Inhabited α] (idx : Nat) (read : Fin P → Nat → α) : α :=
  if hp : 0 < P then read ⟨idx % P, Nat.mod_lt _ hp⟩ (idx / P) else default

theorem at_live {α : Type} [Inhabited α] (s : Nat) (read : Fin P → Nat → α) :
    atInstance (i.val + P*s) read = read i s := by
  have hp : 0 < P := Nat.zero_lt_of_lt i.isLt
  simp [atInstance, hp, Nat.add_mul_div_left, Nat.mod_eq_of_lt i.isLt,
    Nat.div_eq_of_lt i.isLt]

/-- Relate the strict netlist's little-endian decode to the physical bit reader. -/
theorem read_decode (u v : Bits) (a n : Nat) (eq : ∀ b < n, u (a+b) = v b) :
    ((decode u a n).val : ℤ) = (bitValue v n : ℤ) := by
  apply congrArg Int.ofNat
  rw [← bitValue_of_testBit (decode u a n).val n (decode u a n).isLt]
  apply bitValue_congr
  intro b hb
  rw [← eq b hb]
  clear eq
  induction n generalizing a b with
  | zero => lia
  | succ n ih =>
    change (Nat.bit (_root_.Gadget.Netlist.parity u [a]) (decode u (a+1) n).val).testBit b = _
    cases b with
    | zero => simp [_root_.Gadget.Netlist.parity]
    | succ b => rw [Nat.testBit_bit_succ, ih _ _ (by lia)]; congr 1; lia

end MldsaGkr.Bridge.PhysicalGadgets
