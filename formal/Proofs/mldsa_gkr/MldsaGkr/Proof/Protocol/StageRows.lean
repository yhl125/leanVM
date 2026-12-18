import MldsaGkr.Proof.Protocol.GadgetBits
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open MldsaGkr.Bridge MldsaGkr.Bridge.PhysicalGadgets
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
noncomputable section
local macro "appendAddress" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.GadgetLayer.Family `MldsaGkr.Reduction.GadgetLayer.append_address))

def localForm (f : TerminalDraw.Family) (mem slot b : Nat) : BitForm :=
  match f with
  | .pw => pwBits (slot/256) (slot%256) b
  | _ => bfBits (member (bfIndex f) mem).val (slot/128) (slot%128) b

theorem packed_indices {h t} (m : Bits t) (s : SelectionHandoff.Slot) (sig : Bits h) :
    (packedIndex h t (m,s,sig)).val = (address h sig).val + 2^h*(s.val+1024*(address t m).val) := by
  change (address _ (Fin.append sig (Fin.append ((address 10).symm s) m))).val = _
  simp only [appendAddress,Equiv.apply_symm_apply,Nat.reducePow]

theorem position_index {h} (i : Lane) (sig : Bits h) :
    (positionIndex h (i,sig)).val = i.val + 16*(address h sig).val := by
  change (address _ (Fin.append ((address 4).symm i) sig)).val = _
  simp only [appendAddress,Equiv.apply_symm_apply,Nat.reducePow]

theorem local_form_truth {h} (g : Records.Stack (2^(4+h))) (f : TerminalDraw.Family)
    (mem : Bits (memberBits f)) (s : SelectionHandoff.Slot) (i : Fin (2^(4+h))) (b : Fin (inputWidth f)) :
    bitFormRead g i (localForm f (address _ mem) s.val b.val) = inputRow g f mem s i b.val := by
  have lt : s.val < 1024 := s.isLt
  have div128 (m : Nat) : ((s.val + 1024*m)/128)%8 = s.val/128 := by lia
  have mod128 (m : Nat) : (s.val + 1024*m)%128 = s.val%128 := by lia
  have mem1024 (m : Nat) : (s.val + 1024*m)/1024 = m := by lia
  cases f with
  | pw =>
    have e := pw_bits_read g i (Fin.ofNat 4 (s.val/256)) (Fin.ofNat 256 s.val) b.val
    simpa only [localForm,inputRow,pwRows,at_live,Fin.val_ofNat,Nat.mod_eq_of_lt (by lia : s.val/256 < 4)] using e
  | eightButterflies | fourButterflies | oneButterfly =>
    simp only [inputRow,bfRows,at_live,mem1024]
    rw [←bf_bits_read]
    simp only [localForm,Fin.val_ofNat,div128,mod128]

def gadgetPosition (p : Nat) (c : GadgetClaim) (i : Nat) :=
  eqAt (c.point.take (p-4)) (i/16) * c.mu.getD (i%16) 0

def gadgetLocal (p : Nat) (f : TerminalDraw.Family) (c : GadgetClaim) (stage mem slot : Nat) :=
  let pt := c.point.drop (p-4)
  match f with
  | .pw => eqAt (pt.take 8) (slot%256) * eqAt (pt.drop 8) (slot/256)
  | _ => if slot/128 = stage then eqAt (pt.take 7) (slot%128) * eqAt (pt.drop 10) mem else 0

def familyRowAt (p : Nat) (f : TerminalDraw.Family) (c : GadgetClaim) (target : E) (stage : Nat) : SparseRow E p :=
  Pi.single none target + ∑ m : Fin (2^memberBits f), ∑ s : SelectionHandoff.Slot,
    gadgetLocal p f c stage m s • ∑ i : Fin (2^p), gadgetPosition p c i •
      ∑ j : Fin (inputWidth f), c.weights.getD j 0 • bitFormRow i (localForm f m s j)

theorem family_row_physical {h} (g : Records.Stack (2^(4+h))) (f : TerminalDraw.Family)
    (c : Claim E (High h (memberBits f)) (inputWidth f)) (target : E) (stage : Nat) :
    rowValue g (familyRowAt (4+h) f (wireClaim c) target stage) =
      target + ∑ m : Bits (memberBits f), ∑ s : SelectionHandoff.Slot, ∑ sig : Bits h,
        gadgetLocal (4+h) f (wireClaim c) stage (address _ m) s *
        eqAt ((List.ofFn c.point).take h) (address h sig) *
        ∑ j, c.weights j * ∑ i, FixedProjection.bitE (inputs g f (packedIndex h _ (m,s,sig)) i j) * c.mu i := by
  have lit (v : E) : rowValue g (Pi.single none v) = v := by simp [rowValue,lhs]
  unfold familyRowAt
  rw [map_add,lit,map_sum,←(address (memberBits f)).sum_comp]
  apply congrArg (target + ·)
  apply sum_congr rfl
  intro m _
  rw [map_sum]
  apply sum_congr rfl
  intro s _
  rw [map_smul,smul_eq_mul,map_sum,←(positionIndex h).sum_comp,Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro sig _
  let v := gadgetLocal (4+h) f (wireClaim c) stage (address _ m) s
  let e := eqAt ((List.ofFn c.point).take h) (address _ sig)
  have weight (i : Lane) : gadgetPosition (4+h) (wireClaim c) (positionIndex h (i,sig)) = e * c.mu i := by
    simp only [gadgetPosition,wireClaim,show 4+h-4=h by lia,position_index,
      Nat.add_mul_div_left _ _ (by decide : 0<16),Nat.div_eq_of_lt i.isLt,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some,e]
  have w (j : Fin (inputWidth f)) : (wireClaim c).weights.getD j 0 = c.weights j := by
    simp [wireClaim,List.getD_eq_getElem?_getD]
  simp only [map_smul,map_sum,smul_eq_mul,form_physical,w,weight,
    inputs,Equiv.symm_apply_apply]
  rw [mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  dsimp only [e]
  rw [local_form_truth]
  ring

end
end MldsaGkr.Proof.Protocol

