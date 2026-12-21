import MldsaGkr.Proof.Protocol.BoundaryStages
import MldsaGkr.Proof.Protocol.Physical.SlotValues
import MldsaGkr.Proof.Protocol.Physical.GadgetShapes

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
open Profiles (Variant)
open Verifier.Sets (params retained outputBase quotientBase auxBase Kind boundaryStart)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Family
variable (V : Variant)
open Linear

private theorem scaled_slot (rhs : Bool) (p : Nat) (f : Kind) (c : GadgetClaim)
    (y z wd : List E) (m s : Nat) :
    stagePositionValue rhs p c y * slotEval V f c (if rhs then 1 else 0) (localBit rhs z wd) m s =
      slotEval V f c (stageOne rhs c) (stageBitAt rhs c p y (localBit rhs z wd)) m s := by
  rw [slot_scale]
  unfold stageBitAt
  cases rhs <;> simp [stagePositionValue,stageOne,localBit]

def bfStage (pt : List E) (f : Kind) (c : GadgetClaim) (one : E)
    (bit : Nat → E) (t : Nat) :=
  ∑ m : Fin (2^f.extra), eqAt (pt.drop 10) m *
    ∑ j ∈ range 128, eqAt (pt.take 7) j * (((members V f)[m.val]?).map fun pi => bfAt V c one bit pi t j).getD 0

def pwStage (pt : List E) (c : GadgetClaim) (bit : Nat → E) :=
  ∑ l ∈ range 8, eqAt (pt.drop 8) l * ∑ j ∈ range 256, eqAt (pt.take 8) j * pwAt V c bit l j

private theorem slot_blocks (n k : Nat) (dim : 1024 = n*k) (F : Nat → Nat → E) :
    (∑ s : SelectionHandoff.Slot, F (s.val/k) (s.val%k)) =
      ∑ i ∈ range n, ∑ j ∈ range k, F i j := by
  rw [Fin.sum_univ_eq_sum_range (fun s => F (s/k) (s%k)),dim,range_blocks]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j hj
  have lt := mem_range.mp hj
  rw [Nat.mul_add_div (Nat.zero_lt_of_lt lt),Nat.div_eq_of_lt lt,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt lt]

private theorem weighted_block {k} (A : Nat → E) (v w : E) (F : Nat → E)
    (ha : ∑ j ∈ range k, A j = 1) :
    (∑ j ∈ range k, A j*w*(v+F j)) = w*(v+∑ j ∈ range k, A j*F j) := by
  simp only [mul_comm _ w,mul_assoc,←mul_sum]
  simp only [mul_add,sum_add_distrib,←sum_mul,ha,one_mul]

private theorem bf_split (A B : Nat → E) (v : E) (F : Nat → Nat → Nat → E) (m t : Nat) (ht : t < 8)
    (ha : ∑ j ∈ range 128, A j = 1) :
    (∑ s : SelectionHandoff.Slot, (if s.val/128=t then A (s.val%128)*B m else 0) *
      (v + F m (s.val/128) (s.val%128))) =
      B m * (v + ∑ j ∈ range 128, A j * F m t j) := by
  rw [slot_blocks 8 128 rfl (fun i j => (if i=t then A j*B m else 0)*(v+F m i j))]
  rw [sum_comm]
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_range,ht,ite_true]
  exact weighted_block A v _ _ ha

private theorem pw_split (A B : Nat → E) (v : E) (F : Nat → Nat → E)
    (ha : ∑ j ∈ range 256, A j = 1) (hb : ∑ l ∈ range 8, B l = 1) :
    (∑ m : Fin 2, ∑ s : SelectionHandoff.Slot,
      A ((1024*m.val+s.val)%256)*B ((1024*m.val+s.val)/256)*
        (v+F ((1024*m.val+s.val)/256) ((1024*m.val+s.val)%256))) =
      v + ∑ l ∈ range 8, B l * ∑ j ∈ range 256, A j*F l j := by
  let G := fun i => A (i%256)*B (i/256)*(v+F (i/256) (i%256))
  have e : (∑ m : Fin 2, ∑ s : SelectionHandoff.Slot, G (1024*m.val+s.val)) =
      ∑ i ∈ range (8*256), G i := by
    rw [show 8*256=2*1024 by decide,range_blocks]
    rw [←Fin.sum_univ_eq_sum_range (fun i => ∑ s ∈ range 1024, G (1024*i+s))]
    apply sum_congr rfl
    intro i _
    exact Fin.sum_univ_eq_sum_range (fun s => G (1024*i.val+s)) _
  rw [e,range_blocks]
  have get (i j : Nat) (hj : j ∈ range 256) :
      G (256*i+j) = A j*B i*(v+F i j) := by
    unfold G
    have := mem_range.mp hj
    rw [show (256*i+j)%256 = j by omega,show (256*i+j)/256 = i by omega]
  have inner (i : Nat) : (∑ j ∈ range 256, G (256*i+j)) = B i * (v+∑ j ∈ range 256, A j*F i j) :=
    (sum_congr rfl (get i)).trans (weighted_block A v _ _ ha)
  simp_rw [inner,mul_add,sum_add_distrib,←sum_mul,hb,one_mul]

theorem eval_bf_row {h} (rhs : Bool) (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=4+h) (hw : wd.length=17)
    (f : Kind) (bf : f.family ≠ .pw) (c : GadgetClaim) (v : E) (t : Fin 8)
    (hc : c.point.length=h+10+f.extra) (hm : c.mu.length=16) :
    evalSide rhs x (familyRowAt V (4+h) f c v t.val) = (if rhs then v else 0) + claimW c 0 * stageOne rhs c +
      bfStage V (c.point.drop h) f c (stageOne rhs c) (stageBitAt rhs c (4+h) y (localBit rhs z wd)) t := by
  let pt := c.point.drop h
  let A := fun j => eqAt (pt.take 7) j
  let B := fun m => eqAt (pt.drop 10) m
  have aLen : (pt.take 7).length=7 := by simp [pt,hc]; lia
  have bLen : (pt.drop 10).length=f.extra := by simp [pt,hc]
  have ha : ∑ j ∈ range 128, A j = 1 := by simpa only [aLen,Nat.reducePow] using sum_eqAt (pt.take 7)
  have hb : ∑ m : Fin (2^f.extra), B m = 1 := by
    rw [Fin.sum_univ_eq_sum_range B]; simpa only [bLen] using sum_eqAt (pt.drop 10)
  have loc (m s : Nat) : gadgetLocal (4+h) f c t m s = if s/128=t.val then A (s%128)*B m else 0 := by
    cases f <;> first | contradiction | simp only [gadgetLocal,show 4+h-4=h by lia,A,B,pt]
  rw [eval_family V rhs x z y wd split hz hy hw f c v t (by lia) hm,add_assoc]
  apply congrArg ((if rhs then v else 0) + ·)
  simp_rw [scaled_slot,bf_slot_eval V f bf,loc]
  unfold bfStage
  let v₀ := claimW c 0 * stageOne rhs c
  let F := fun (m s j : Nat) => ((members V f)[m]?.map fun pi => bfAt V c (stageOne rhs c)
    (stageBitAt rhs c (4+h) y (localBit rhs z wd)) pi s j).getD 0
  change (∑ m : Fin (2^f.extra), ∑ s : SelectionHandoff.Slot, _ * (v₀+F m (s.val/128) (s.val%128))) =
    v₀ + ∑ m : Fin (2^f.extra), B m * ∑ j ∈ range 128, A j * F m t j
  simp_rw [bf_split A B v₀ F _ t t.isLt ha,mul_add,sum_add_distrib,←sum_mul,hb,one_mul]

theorem eval_pw_row {h} (rhs : Bool) (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=4+h) (hw : wd.length=17)
    (c : GadgetClaim) (v : E) (hc : c.point.length=h+11) (hm : c.mu.length=16) :
    evalSide rhs x (familyRowAt V (4+h) .pointwise c v 0) = (if rhs then v else 0) + claimW c 0 * stageOne rhs c +
      pwStage V (c.point.drop h) c (stageBitAt rhs c (4+h) y (localBit rhs z wd)) := by
  let pt := c.point.drop h
  have aLen : (pt.take 8).length=8 := by simp [pt,hc]
  have bLen : (pt.drop 8).length=3 := by simp [pt,hc]
  have ha : ∑ j ∈ range 256, eqAt (pt.take 8) j = 1 := by simpa only [aLen,Nat.reducePow] using sum_eqAt (pt.take 8)
  have hb : ∑ j ∈ range 8, eqAt (pt.drop 8) j = 1 := by simpa only [bLen,Nat.reducePow] using sum_eqAt (pt.drop 8)
  rw [eval_family V rhs x z y wd split hz hy hw .pointwise c v 0 (by lia) hm,add_assoc]
  apply congrArg ((if rhs then v else 0) + ·)
  simp_rw [scaled_slot,pw_slot_eval]
  simp only [gadgetLocal,show 4+h-4=h by lia]
  exact pw_split (eqAt (pt.take 8)) (eqAt (pt.drop 8)) (claimW c 0 * stageOne rhs c)
    (pwAt V c (stageBitAt rhs c (4+h) y (localBit rhs z wd))) ha hb

end Family
end
end MldsaGkr.Proof.Protocol.Physical
