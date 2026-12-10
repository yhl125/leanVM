import MldsaGkr.Proof.Protocol.PhysicalInputs
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Bridge MldsaGkr.Reduction LinearConsistency
open MldsaGkr.Bridge.PhysicalGadgets MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.MatrixRows
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
noncomputable section

def butterflyAddr (s j side : Nat) :=
  let d := 2^(7-s)
  (2*(j/d)+side)*d+j%d

theorem butterfly_addr (s : Fin 8) (j : Fin 128) (side : Bool) :
    butterflyAddr s j side.toNat = (MldsaGkr.Lattice.address s j side).val := by
  cases side <;> simp [butterflyAddr,MldsaGkr.Lattice.address,MldsaGkr.Lattice.half,Nat.add_mul] <;> ring

def bfBits (m s j b : Nat) : BitForm :=
  if b = 0 then (true,[])
  else if b < 24 then oldBits m s (butterflyAddr s j 0) (b-1)
  else if b < 47 then oldBits m s (butterflyAddr s j 1) (b-24)
  else if b < 70 then tap (outputBase m s (b-47) + butterflyAddr s j 0)
  else if b < 93 then tap (outputBase m s (b-70) + butterflyAddr s j 1)
  else if b < 119 then tap (auxBase m s (b-93) + j)
  else (false,[])

def pwBits (r f b : Nat) : BitForm :=
  if b = 0 then (true,[])
  else if b < 93 then tap (columnOffset .ah (256*(4*r+(b-1)/23)+f) ((b-1)%23))
  else if b < 185 then tap (outputBase ((b-93)/23) 7 ((b-93)%23)+f)
  else if b < 208 then tap (outputBase 12 7 (b-185)+f)
  else if b < 231 then tap (outputBase (8+r) 7 (b-208)+f)
  else if b < 254 then tap (outputBase (4+r) 7 (b-231)+f)
  else if b < 280 then tap (quotientBase (b-254)+256*r+f)
  else (false,[])

theorem tap_value {P} (g : Records.Stack P) (i : Fin P) (a : Nat) : bitFormRead g i (tap a) = plane g i a := by
  simp [bitFormRead,tap]

theorem bf_bits_read {P} (g : Records.Stack P) (i : Fin P) (m : Fin 13) (s : Fin 8) (j : Fin 128) (b : Nat) :
    bitFormRead g i (bfBits m s j b) = bfInput g i m s j b := by
  have l := butterfly_addr s j false
  have r := butterfly_addr s j true
  simp only [Bool.toNat_false] at l
  simp only [Bool.toNat_true] at r
  unfold bfBits bfInput
  split_ifs <;> first
    | rfl
    | exact (tap_value ..)
    | rw [l]; exact old_physical g i m s _ ⟨_,by lia⟩
    | rw [r]; exact old_physical g i m s _ ⟨_,by lia⟩
    | rw [l,tap_value]; rfl
    | rw [r,tap_value]; rfl

set_option maxRecDepth 8192 in
theorem pw_bits_read {P} (g : Records.Stack P) (i : Fin P) (r : Fin 4) (f : Fin 256) (b : Nat) :
    bitFormRead g i (pwBits r f b) = pwInput g i r f b := by
  have last (m : Fin 13) (k : Nat) : stageBit g i m 8 f k = plane g i (outputBase m 7 k+f) := rfl
  unfold pwBits pwInput
  split_ifs <;> first
    | rfl
    | rw [tap_value]; rfl
    | rw [tap_value]; apply congrArg (plane g i); dsimp [MldsaGkr.Lattice.matrixAddr,MldsaGkr.Lattice.rowAddr,Fin.val_ofNat,
        columnOffset,Table.base,Table.height,stageBit,MldsaGkr.Lattice.zMember]; lia
    | rw [tap_value,last]; simp only [MldsaGkr.Lattice.zMember,Fin.val_ofNat,Nat.mod_eq_of_lt (by lia : (b-93)/23 < 4)]

end
end MldsaGkr.Proof.Protocol

