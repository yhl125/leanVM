import MldsaGkr.Bridge.Gadget.Binding
import MldsaGkr.Bridge.Records

namespace MldsaGkr.Bridge.StageZero
open MldsaGkr.Lattice MldsaGkr.Rows MLDSA.Lemmas.ZEncoding Records
open _root_.Gadget.Netlist (Bits decode)

/-- The same BF rows and trace as the butterfly boundary, at any position in the padded batch. -/
structure Boundary {P : Nat} (i : Fin P) where
  rows : Fin 3 × Nat → Bits
  W : Fin 13 → Trace
  k' : Fin 13 → Aux
  ep : Fin 13 → Aux
  em : Fin 13 → Aux
  ports : ∀ p h j, Gadget.BFPorts (rows (Gadget.bfInstance i p h j))
    (W p) (k' p) (ep p) (em p) h j

variable {P : Nat} {i : Fin P}

/-- At stage zero the side is bit 7, and the other seven bits are the ordinal. -/
def bfBit (B : Boundary i) (p : Fin 13) (t : Fin 256) (b : Nat) : Bool :=
  B.rows (Gadget.bfInstance i p 0 ⟨t.val % 128, Nat.mod_lt _ (by decide)⟩)
    ((if t.val < 128 then 1 else 24) + b)

private theorem decode_bit (u : Bits) (s n b : Nat) (hb : b < n) :
    (decode u s n).val.testBit b = u (s+b) := by
  induction n generalizing s b with
  | zero => lia
  | succ n ih =>
    change (Nat.bit (_root_.Gadget.Netlist.parity u [s]) (decode u (s+1) n).val).testBit b = _
    cases b with
    | zero => simp [_root_.Gadget.Netlist.parity]
    | succ b => rw [Nat.testBit_bit_succ, ih _ _ (by lia)]; congr 1; lia

theorem bfWord (B : Boundary i) (p : Fin 13) (t : Fin 256) :
    B.W p 0 t = (bitValue (bfBit B p t) 23 : ℤ) := by
  let j : Fin 128 := ⟨t.val % 128, Nat.mod_lt _ (by decide)⟩
  let u := B.rows (Gadget.bfInstance i p 0 j)
  have word (s : Nat) : bitValue (fun b => u (s+b)) 23 = (decode u s 23).val := by
    rw [← bitValue_of_testBit (decode u s 23).val 23 (decode u s 23).isLt]
    exact bitValue_congr _ fun b hb => (decode_bit u s 23 b hb).symm
  have h := B.ports p 0 j
  by_cases lo : t.val < 128
  · have addr : MldsaGkr.Lattice.address 0 j false = t := by
      apply Fin.ext; simp [MldsaGkr.Lattice.address, half, j, Nat.mod_eq_of_lt lo, Nat.div_eq_of_lt lo]
    have eq := h.2.1
    rw [addr] at eq
    apply eq.symm.trans
    change ((decode u 1 23).val : ℤ) = (bitValue (fun b => u ((if t.val < 128 then 1 else 24)+b)) 23 : ℤ)
    simpa only [ite_eq_left lo] using congrArg (fun n : Nat => (n : ℤ)) (word 1).symm
  · have addr : MldsaGkr.Lattice.address 0 j true = t := by
      apply Fin.ext
      simp [MldsaGkr.Lattice.address, half, j]
      lia
    have eq := h.2.2.1
    rw [addr] at eq
    apply eq.symm.trans
    change ((decode u 24 23).val : ℤ) = (bitValue (fun b => u ((if t.val < 128 then 1 else 24)+b)) 23 : ℤ)
    simpa only [ite_eq_right lo] using congrArg (fun n : Nat => (n : ℤ)) (word 24).symm

/-- A constraintRows table column at a 1,024-row address in the interleaved K-word stack. -/
def planeBit (g : Stack P) (i : Fin P) (base col : Nat) (a : Fin 1024) : Bool :=
  let off := base + 1024*col + a.val
  if h : off/64 < 65536 then
    (g ⟨i.val + P*(off/64), calc
      _ < P*(off/64+1) := by rw [Nat.mul_succ]; lia
      _ ≤ P*65536 := Nat.mul_le_mul_left _ h⟩).getLsbD (off%64)
  else false

def zdCol (g : Stack P) (i : Fin P) (j : Fin 4) (t : Fin 256) (b : Nat) :=
  planeBit g i 1641472 b (rowAddr j t)

/-- Read the affine port with the 100 committed AND outputs starting at column 18. -/
def zc (col : Nat → Bool) := port "zc" ((Response col).read col 18).2

def rdRow (g : Stack P) (i : Fin P) (a : Fin 1024) : BitVec 189 :=
  BitVec.ofNat 189 (bitValue (fun b => planeBit g i 1447936 b a) 189)

theorem rdRow_bit (g : Stack P) (i : Fin P) (a : Fin 1024) (b : Nat) (hb : b < 189) :
    (rdRow g i a).getLsbD b = planeBit g i 1447936 b a := by
  simp only [rdRow, BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bitValue_lt _ _)]
  exact bitValue_testBit _ _ _ hb

end MldsaGkr.Bridge.StageZero
