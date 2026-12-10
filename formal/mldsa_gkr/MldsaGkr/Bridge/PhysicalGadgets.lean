import MldsaGkr.Bridge.PhysicalGadgets.Butterfly

namespace MldsaGkr.Bridge.PhysicalGadgets
open MldsaGkr.Lattice Records
open _root_.Gadget.Netlist (Bits Pointwise.operandsA Pointwise.operandsZ)

variable {P : Nat} (g : Stack P) (i : Fin P)

def pwInput (r : Fin 4) (f : Fin 256) (b : Nat) : Bool :=
  if b = 0 then true
  else if b < 93 then
    let j := Fin.ofNat 4 ((b-1)/23)
    MatrixRows.plane g i (1327104 + 4096*((b-1)%23) + (matrixAddr r j f).val)
  else if b < 185 then
    let j := Fin.ofNat 4 ((b-93)/23)
    stageBit g i (zMember j) 8 f ((b-93)%23)
  else if b < 208 then stageBit g i 12 8 f (b-185)
  else if b < 231 then stageBit g i (tMember r) 8 f (b-208)
  else if b < 254 then stageBit g i (wMember r) 8 f (b-231)
  else if b < 280 then quotientBit g i (rowAddr r f) (b-254)
  else false

def pwRows (idx : Nat) : Bits :=
  atInstance idx fun i : Fin P => fun slot =>
    pwInput g i (Fin.ofNat 4 (slot/256)) (Fin.ofNat 256 slot)

theorem pw_live (r : Fin 4) (f : Fin 256) :
    pwRows g (Gadget.pwInstance i r f) = pwInput g i r f := by
  simp only [pwRows, Gadget.pwInstance, rowAddr, at_live]
  congr 1 <;> apply Fin.ext <;> simp only [Fin.val_ofNat] <;> lia

theorem pw_ports_of_stack (r : Fin 4) (f : Fin 256) :
    Gadget.PWPorts (pwRows g (Gadget.pwInstance i r f)) (boundary g i).W
      (fun a => (MatrixRows.ahValue g i a : ℤ)) (K g i) r f := by
  rw [pw_live]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply read_decode
    intro b hb
    have memberEq : Fin.ofNat 4 ((1+23*j.val+b-1)/23) = j := by
      apply Fin.ext; simp only [Fin.val_ofNat]; lia
    simp (disch := lia) only [pwInput, ite_eq_right, ite_eq_left, memberEq]
    congr 2; lia
  · intro j
    apply read_decode
    intro b hb
    have memberEq : Fin.ofNat 4 ((93+23*j.val+b-93)/23) = j := by
      apply Fin.ext; simp only [Fin.val_ofNat]; lia
    simp (disch := lia) only [pwInput, ite_eq_right, ite_eq_left, memberEq]
    congr 1; lia
  all_goals
    apply read_decode
    intro b hb
    simp (disch := lia) only [pwInput, ite_eq_left, ite_eq_right, Nat.add_sub_cancel_left]

end MldsaGkr.Bridge.PhysicalGadgets
