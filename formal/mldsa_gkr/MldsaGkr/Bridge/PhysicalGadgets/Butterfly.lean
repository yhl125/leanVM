import MldsaGkr.Bridge.PhysicalGadgets.Stack

namespace MldsaGkr.Bridge.PhysicalGadgets
open MldsaGkr.Lattice Records StageZero
open _root_.Gadget.Netlist (Bits)

variable {P : Nat} (g : Stack P) (i : Fin P)

def bfInput (m : Fin 13) (h : Fin 8) (j : Fin 128) (b : Nat) : Bool :=
  if b = 0 then true
  else if b < 24 then stageBit g i m h.castSucc (MldsaGkr.Lattice.address h j false) (b-1)
  else if b < 47 then stageBit g i m h.castSucc (MldsaGkr.Lattice.address h j true) (b-24)
  else if b < 70 then stageBit g i m h.succ (MldsaGkr.Lattice.address h j false) (b-47)
  else if b < 93 then stageBit g i m h.succ (MldsaGkr.Lattice.address h j true) (b-70)
  else if b < 119 then auxBit g i m h j (b-93)
  else false

def member (family : Fin 3) (t : Nat) : Fin 13 := Fin.ofNat 13
  (if family = 0 then (if t < 4 then t else t+4) else if family = 1 then t+4 else 12)

private theorem member_live (m : Fin 13) :
    member (Gadget.familyMember m).1 (Gadget.familyMember m).2 = m := by
  revert m; decide

def bfRows (idx : Fin 3 × Nat) : Bits :=
  atInstance idx.2 fun i : Fin P => fun slot =>
    bfInput g i (member idx.1 (slot/1024)) (Fin.ofNat 8 (slot/128)) (Fin.ofNat 128 slot)

theorem bf_live (m : Fin 13) (h : Fin 8) (j : Fin 128) :
    bfRows g (Gadget.bfInstance i m h j) = bfInput g i m h j := by
  simp only [bfRows, Gadget.bfInstance, Gadget.slot, at_live]
  rw [show (128*h.val+j.val+1024*(Gadget.familyMember m).2)/1024 =
    (Gadget.familyMember m).2 by lia, member_live]
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> lia

theorem bf_ports_of_stack (m : Fin 13) (h : Fin 8) (j : Fin 128) :
    Gadget.BFPorts (bfRows g (Gadget.bfInstance i m h j)) (W g i m)
      (kPrime g i m) (flag g i 24 m) (flag g i 25 m) h j := by
  rw [bf_live]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  all_goals
    apply read_decode
    intro b hb
    simp (disch := lia) only [bfInput, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left]

def boundary : Boundary i :=
  ⟨bfRows g, W g i, kPrime g i, flag g i 24, flag g i 25, bf_ports_of_stack g i⟩

private theorem first_bit (m : Fin 13) (t : Fin 256) (b : Fin 23) :
    bfBit (boundary g i) m t b = initial g i m t b := by
  let j := Fin.ofNat 128 t.val
  change bfRows g (Gadget.bfInstance i m 0 j) _ = _
  rw [bf_live]
  by_cases lo : t.val < 128
  · have addr : MldsaGkr.Lattice.address 0 j false = t := by
      apply Fin.ext; simp [MldsaGkr.Lattice.address, half, j, Nat.mod_eq_of_lt lo,
        Nat.div_eq_of_lt lo]
    simp (disch := lia) only [lo, bfInput, ite_eq_left, ite_eq_right, addr, stageBit, Fin.val_castSucc,
      Fin.val_zero, Nat.add_sub_cancel_left]
  · have addr : MldsaGkr.Lattice.address 0 j true = t := by
      apply Fin.ext; simp [MldsaGkr.Lattice.address, half, j]; lia
    simp (disch := lia) only [lo, bfInput, ite_eq_left, ite_eq_right, addr, stageBit, Fin.val_castSucc,
      Fin.val_zero, Nat.add_sub_cancel_left]

theorem stage_zero_gathers :
    (∀ j t (b : Fin 23), bfBit (boundary g i) (zMember j) t b =
      (zc (zdCol g i j t))[b.val]!) ∧
    T1Wiring g (boundary g i) ∧ RDWiring g (boundary g i) ∧
    BallCells.ChallengePolynomial g (boundary g i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals try simp only [T1Wiring, RDWiring, BallCells.ChallengePolynomial]
  all_goals intros; rw [first_bit]
  all_goals simp (disch := lia) [initial, zMember, tMember, wMember, dite_eq_left, dite_eq_right, zd_affine_eq]

end MldsaGkr.Bridge.PhysicalGadgets
