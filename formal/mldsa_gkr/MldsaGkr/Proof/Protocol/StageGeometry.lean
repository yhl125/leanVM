import MldsaGkr.Proof.Protocol.StageRows
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open MldsaGkr.Bridge
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 16384
local macro "packTruth" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.StageTargets `MldsaGkr.Proof.Protocol.true_pack))
local macro "stageIndex" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.StageTargets `MldsaGkr.Proof.Protocol.stageIndex))
local macro "laneSum" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.StageTargets `MldsaGkr.Proof.Protocol.laneSum))

private theorem low_weight (pt : List E) (h k : Nat) (fit : h+k ≤ pt.length)
    (sig addr : Nat) (lt : sig < 2^h) :
    eqAt (pt.take (h+k)) (sig+2^h*addr) =
      eqAt (pt.take h) sig * eqAt ((pt.drop h).take k) (addr%2^k) := by
  have len : (pt.take h).length = h := by simp; lia
  have len' : ((pt.drop h).take k).length = k := by simp; lia
  have e := eqAt_append_split (pt.take h) ((pt.drop h).take k) (l := sig) (by rwa [len]) addr
  rw [len] at e
  rw [List.take_add,e,eqAt_mod ((pt.drop h).take k) addr,len']

private theorem bf_weight {h t w} (c : Claim E (High h t) w) (m : Bits t) (s : SelectionHandoff.Slot)
    (sig : Bits h) (stage : Fin 8) (u : E) :
    let v := packedIndex h t (m,s,sig)
    let pt := List.ofFn c.point
    (if stageIndex h v.val = stage then
      eqAt (pt.take (h+7)) v * eqAt (pt.drop ((h+7)+3)) ((v.val/2^(h+7))/8) * u else 0) =
      (if s.val/128 = stage.val then eqAt ((pt.drop h).take 7) (s.val%128) *
        eqAt ((pt.drop h).drop 10) (address t m) else 0) * eqAt (pt.take h) (address h sig) * u := by
  dsimp only
  rw [packed_indices]
  have small := (address h sig).isLt
  have lt : s.val < 1024 := s.isLt
  have div : ((address h sig).val + 2^h*(s.val+1024*(address t m).val))/2^(h+7) =
      (s.val+1024*(address t m).val)/128 := by
    rw [pow_add,←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt small,Nat.zero_add]
    rfl
  have idx : stageIndex h ((address h sig).val + 2^h*(s.val+1024*(address t m).val)) = stage ↔
      s.val/128 = stage.val := by
    rw [Fin.ext_iff]
    change (_/2^(h+7))%8 = _ ↔ _
    rw [div]
    lia
  rw [div,show (s.val+1024*(address t m).val) / 128 / 8 = (address t m).val by lia]
  simp only [idx]
  rw [low_weight _ h 7 (by simp [High]; lia) _ _ small]
  simp only [Nat.reducePow,List.drop_drop,show (s.val+1024*(address t m).val)%128 = s.val%128 by lia,
    show h+7+3=h+10 by lia]
  split_ifs <;> ring

theorem bf_row_truth {h} (g : Records.Stack (2^(4+h))) (f : TerminalDraw.Family) (bf : f ≠ .pw)
    (c : Claim E (High h (memberBits f)) (inputWidth f)) (stage : Fin 8) (v : E) :
    rowValue g (familyRowAt (4+h) f (wireClaim c) v stage.val) =
      v + stageValue c (inputs g f) stage := by
  rw [family_row_physical,stageValue,←(packedIndex h (memberBits f)).sum_comp,Fintype.sum_prod_type]
  apply congrArg (v + ·)
  apply sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro sig _
  let w := laneSum c (inputs g f) (packedIndex h _ (m,s,sig))
  have eq := bf_weight c m s sig stage w
  have localB (c' : GadgetClaim) (m' j' : Nat) : gadgetLocal (4+h) f c' stage m' j' =
      (if j'/128 = stage.val then eqAt ((c'.point.drop h).take 7) (j'%128) *
        eqAt ((c'.point.drop h).drop 10) m' else 0) := by
    cases f <;> first | contradiction | simp only [gadgetLocal,show 4+h-4=h by lia]
  rw [localB]
  exact eq.symm

private theorem pw_weight {h} (c : Claim E (High h 0) 280) (m : Bits 0)
    (s : SelectionHandoff.Slot) (sig : Bits h) :
    eqAt (List.ofFn c.point) (packedIndex h 0 (m,s,sig)) =
      gadgetLocal (4+h) .pw (wireClaim c) 0 (address 0 m) s.val *
      eqAt ((List.ofFn c.point).take h) (address h sig) := by
  let pt := List.ofFn c.point
  have hl : pt.length = h+10 := by simp [pt,High]
  have highLen : (pt.take h).length = h := by simp [hl]
  have freqLen : ((pt.drop h).take 8).length = 8 := by simp [hl]
  have md : (address 0 m).val = 0 := by have e := (address 0 m).isLt; change _ < 1 at e; lia
  rw [packed_indices,md,Nat.mul_zero,Nat.add_zero]
  change eqAt pt _ = _
  conv_lhs => rw [←List.take_append_drop h pt]
  have eq := eqAt_append_split (pt.take h) (pt.drop h) (l := (address h sig).val)
    (by rw [highLen]; exact (address h sig).isLt) s.val
  rw [highLen] at eq
  rw [eq]
  have split : pt.drop h = (pt.drop h).take 8 ++ (pt.drop h).drop 8 := (List.take_append_drop ..).symm
  conv_lhs => arg 2; rw [split,eqAt_append,eqAt_mod ((pt.drop h).take 8) s.val,freqLen]
  change _ = (eqAt ((pt.drop (4+h-4)).take 8) _ * eqAt ((pt.drop (4+h-4)).drop 8) _) * _
  rw [show 4+h-4=h by lia,mul_comm]
  rfl

theorem pw_row_truth {h} (g : Records.Stack (2^(4+h))) (c : Claim E (High h (memberBits .pw)) (inputWidth .pw)) (v : E) :
    rowValue g (familyRowAt (4+h) .pw (wireClaim c) v 0) = v + c.trueValue (inputs g .pw) := by
  rw [family_row_physical g .pw c v 0,packTruth,←(packedIndex h (memberBits .pw)).sum_comp,Fintype.sum_prod_type]
  apply congrArg (v + ·)
  apply sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro sig _
  exact congrArg (· * _) (pw_weight c m s sig).symm

end
end MldsaGkr.Proof.Protocol

