import MldsaGkr.Proof.Protocol.StageRows
import MldsaGkr.Proof.Protocol.Physical.GadgetBits

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open Verifier.Sets (params retained base outputBase quotientBase auxBase Kind)
open MldsaGkr.Bridge.Sets (View position Stack bitAt pickSet)
open MldsaGkr.Reduction
open MldsaGkr.Lattice.Parametric (Member)
open FixedProjection (bitE)
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Linear
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace Family
variable (v : Variant)
variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B] [Module E A] [Module E B]

open GadgetLayer FixedProjection TerminalDraw LeanVM.Protocol.KeccakGkr Finset
open MldsaGkr.Verifier (GadgetClaim)

def members (f : Kind) := (Verifier.Sets.Data.members v).getD (bfIndex f).val []

def localForm (bit : Nat → A) (one : A) (f : Kind) (mem slot b : Nat) : A :=
  if f.family = .pw then
    pwBits v bit one ((1024*mem+slot)/256) ((1024*mem+slot)%256) b
  else match (members v f)[mem]? with
  | some m => bfBits v bit one m (slot/128) (slot%128) b
  | none => if b = 0 then one else 0

theorem map_local (M : A →ₗ[E] B) (bit : Nat → A) (one : A) (f : Kind) (m s b : Nat) :
    M (localForm v bit one f m s b) = localForm v (fun i => M (bit i)) (M one) f m s b := by
  unfold localForm
  split
  · exact map_pw ..
  · cases (members v f)[m]? <;> simp only [map_bf,apply_ite M,map_zero]

theorem member_index (f : Kind) (m : Fin (Reduction.Sets.members (bfIndex f))) :
    (members v f)[m.val]? = (Reduction.Sets.member (params v) (bfIndex f) m.val).map Fin.val := by
  revert m
  cases v <;> cases f <;> decide +kernel

theorem bf_read (x : View) (f : Kind) (hf : f.family ≠ .pw)
    (m : Fin (Reduction.Sets.members (bfIndex f))) (s : SelectionHandoff.Slot) (b : Nat) :
    localForm v (read x) 1 f m s b = FixedProjection.bitE (Reduction.Sets.butterflyRow (params v) x (bfIndex f) m s b) := by
  rw [localForm,ite_eq_right hf,member_index,Reduction.Sets.butterflyRow]
  cases Reduction.Sets.member (params v) (bfIndex f) m.val with
  | some i => exact bf_bits_read v x i ⟨s.val/128,by omega⟩ ⟨s.val%128,by omega⟩ b
  | none =>
    delta Rows.Parametric.zeroTransform
    simp only [Option.map_none]
    split <;> rename_i eq <;> simp [eq]

theorem local_form_truth (x : View) (f : Kind) (m : Fin (2^f.extra)) (s : SelectionHandoff.Slot) (b : Nat) :
    localForm v (read x) 1 f m s b = FixedProjection.bitE (localRow v f x m s b) := by
  cases f
  · exact bf_read v x .sixteen (by decide) m s b
  · exact bf_read v x .eight (by decide) m s b
  · exact bf_read v x .single (by decide) m s b
  · rw [localForm,ite_eq_left (show Kind.pointwise.family = .pw by rfl),localRow]
    exact pw_bits_read v x ⟨1024*m.val+s.val,by have : m.val < 2 := m.isLt; omega⟩ b

theorem local_value {p} (g : Stack (2^p)) (i : Fin (2^p)) (f : Kind)
    (m : Fin (2^f.extra)) (s : SelectionHandoff.Slot) (b : Nat) :
    rowValue g (localForm v (cellRow i) (constantRow (1:E)) f m s b) =
      FixedProjection.bitE (localRow v f (position g i) m s b) := by
  rw [map_local,constant_value,←local_form_truth]
  simp only [cell_value]
  rfl

def gadgetLocal (p : Nat) (f : Kind) (c : GadgetClaim) (stage mem slot : Nat) :=
  let pt := c.point.drop (p-4)
  match f with
  | .pointwise => eqAt (pt.take 8) ((1024*mem+slot)%256) * eqAt (pt.drop 8) ((1024*mem+slot)/256)
  | _ => if slot/128 = stage then eqAt (pt.take 7) (slot%128) * eqAt (pt.drop 10) mem else 0

def familyRowAt (p : Nat) (f : Kind) (c : GadgetClaim) (target : E) (stage : Nat) : SparseRow E p :=
  Pi.single none target + ∑ m : Fin (2^f.extra), ∑ s : SelectionHandoff.Slot,
    gadgetLocal p f c stage m s • ∑ i : Fin (2^p), gadgetPosition p c i •
      ∑ j : Fin (f.inputs v), c.weights.getD j 0 • localForm v (cellRow i) (constantRow (1:E)) f m s j

theorem family_row_physical {h} (g : Stack (2^(4+h))) (f : Kind)
    (c : Claim E (High h f.extra) (f.inputs v)) (target : E) (stage : Nat) :
    rowValue g (familyRowAt v (4+h) f (wireClaim c) target stage) =
      target + ∑ m : Bits f.extra, ∑ s : SelectionHandoff.Slot, ∑ sig : Bits h,
        gadgetLocal (4+h) f (wireClaim c) stage (address _ m) s *
        eqAt ((List.ofFn c.point).take h) (address h sig) *
        ∑ j, c.weights j * ∑ i, FixedProjection.bitE (Family.inputs v g f (packedIndex h _ (m,s,sig)) i j) * c.mu i := by
  have lit (v : E) : rowValue g (Pi.single none v) = v := by simp [rowValue,lhs]
  unfold familyRowAt
  rw [map_add,lit,map_sum,←(address f.extra).sum_comp]
  apply congrArg (target + ·)
  apply sum_congr rfl
  intro m _
  rw [map_sum]
  apply sum_congr rfl
  intro s _
  rw [map_smul,smul_eq_mul,map_sum,←(positionIndex h).sum_comp,Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro sig _
  let e := eqAt ((List.ofFn c.point).take h) (address _ sig)
  have weight (i : Lane) : gadgetPosition (4+h) (wireClaim c) (positionIndex h (i,sig)) = e * c.mu i := by
    simp only [gadgetPosition,wireClaim,show 4+h-4=h by lia,position_index,
      Nat.add_mul_div_left _ _ (by decide : 0<16),Nat.div_eq_of_lt i.isLt,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt i.isLt,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some,e]
  have w (j : Fin (f.inputs v)) : (wireClaim c).weights.getD j 0 = c.weights j := by
    simp [wireClaim,List.getD_eq_getElem?_getD]
  simp only [map_smul,map_sum,smul_eq_mul,local_value,w,weight,
    Family.inputs,inputRow,Equiv.symm_apply_apply]
  rw [mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  dsimp only [e]
  ring

end Family
end
end MldsaGkr.Proof.Protocol.Physical
