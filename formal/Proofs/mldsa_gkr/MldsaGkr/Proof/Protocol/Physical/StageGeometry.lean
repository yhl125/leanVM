import MldsaGkr.Proof.Protocol.StageGeometry
import MldsaGkr.Proof.Protocol.Physical.StageRows

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open MldsaGkr.Bridge
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 16384
open Profiles (Variant)
open Verifier.Sets (Kind)
open Linear
namespace Family
variable (V : Variant)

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

theorem bf_row_truth {h} (g : Bridge.Sets.Stack (2^(4+h))) (f : Kind) (bf : f.family ≠ .pw)
    (c : Claim E (High h f.extra) (f.inputs V)) (stage : Fin 8) (v : E) :
    rowValue g (familyRowAt V (4+h) f (wireClaim c) v stage.val) =
      v + stageValue c (Family.inputs V g f) stage := by
  rw [family_row_physical,stageValue,←(packedIndex h f.extra).sum_comp,Fintype.sum_prod_type]
  apply congrArg (v + ·)
  apply sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro sig _
  let w := laneSum c (Family.inputs V g f) (packedIndex h _ (m,s,sig))
  have eq := bf_weight c m s sig stage w
  have localB (c' : GadgetClaim) (m' j' : Nat) : gadgetLocal (4+h) f c' stage m' j' =
      (if j'/128 = stage.val then eqAt ((c'.point.drop h).take 7) (j'%128) *
        eqAt ((c'.point.drop h).drop 10) m' else 0) := by
    cases f <;> first | contradiction | simp only [gadgetLocal,show 4+h-4=h by lia]
  rw [localB]
  exact eq.symm

private theorem pw_weight {h w} (c : Claim E (High h 1) w) (m : Bits 1)
    (s : SelectionHandoff.Slot) (sig : Bits h) :
    eqAt (List.ofFn c.point) (packedIndex h 1 (m,s,sig)) =
      gadgetLocal (4+h) .pointwise (wireClaim c) 0 (address 1 m) s.val *
      eqAt ((List.ofFn c.point).take h) (address h sig) := by
  let pt := List.ofFn c.point
  have hl : pt.length = h+11 := by simp [pt,High]
  have highLen : (pt.take h).length = h := by simp [hl]
  have freqLen : ((pt.drop h).take 8).length = 8 := by simp [hl]
  let a := s.val+1024*(address 1 m).val
  rw [packed_indices]
  change eqAt pt _ = _
  conv_lhs => rw [←List.take_append_drop h pt]
  have eq := eqAt_append_split (pt.take h) (pt.drop h) (l := (address h sig).val)
    (by rw [highLen]; exact (address h sig).isLt) a
  rw [highLen] at eq
  rw [eq]
  have split : pt.drop h = (pt.drop h).take 8 ++ (pt.drop h).drop 8 := (List.take_append_drop ..).symm
  conv_lhs => arg 2; rw [split,eqAt_append,eqAt_mod ((pt.drop h).take 8) a,freqLen]
  change _ = (eqAt ((pt.drop (4+h-4)).take 8) _ * eqAt ((pt.drop (4+h-4)).drop 8) _) * _
  rw [show 4+h-4=h by lia,mul_comm]
  rw [show a = 1024*(address 1 m).val+s.val by dsimp [a]; omega]
  rfl

theorem pw_row_truth {h} (g : Bridge.Sets.Stack (2^(4+h))) (c : Claim E (High h Kind.pointwise.extra) (Kind.inputs V .pointwise)) (v : E) :
    rowValue g (familyRowAt V (4+h) .pointwise (wireClaim c) v 0) = v + c.trueValue (Family.inputs V g .pointwise) := by
  rw [family_row_physical V g .pointwise c v 0,true_pack,←(packedIndex h Kind.pointwise.extra).sum_comp,Fintype.sum_prod_type]
  apply congrArg (v + ·)
  apply sum_congr rfl
  intro m _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro sig _
  exact congrArg (· * _) (pw_weight c m s sig).symm

end Family
end
end MldsaGkr.Proof.Protocol.Physical
