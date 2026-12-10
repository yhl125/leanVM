import MldsaGkr.Proof.Keccak.Spec
import MldsaGkr.Proof.Keccak.Shape
import LeanVM.Protocol.EndToEnd.Front.RingFidelity

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Bridge
open StatementTree (Shape)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.KeccakGkr Finset

private theorem zeroSelector (xs : List E) :
    prodE (xs.map (1+·)) = eqEval (selectorPoint 0 xs.length) xs := by
  have z (k : ℕ) : selectorPoint 0 k = List.replicate k 0 := by
    rw [Front.selectorPoint_eq_boolPoint]
    simp [boolPoint, List.map_const']
  rw [z,Front.prodE_eq_prod]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,Whir.Complete.eqEval_cons,List.map_cons,List.prod_cons,ih]
    simp

theorem qkAt_zero (n : StatementTree.Shape) (q : Candidate n) (a : ℕ) (ha : a < 2^(16+n.depth)) :
    Front.qkAt 0 q a = qk n (stack n q) a := by
  have hs : 2^(16+n.depth) = n.size*65536 := by rw [pow_add,n.pow_depth,Nat.mul_comm]; rfl
  have h := ha.trans_eq hs
  simp only [Front.qkAt,Nat.zero_add, qk, PhysicalKeccak.stack, StatementHeap.stackWord,
    dite_eq_left h,stack,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (show a < q.values.toArray.size by simpa using ha),
    Option.getD_some]
  rfl

/-- The word-bit weight `wb` from linearAt at a six-coordinate point. -/
def bitWeight (z : List E) : E :=
  (List.range 64).foldl (fun s i => s + (eqKernel z).toArray.getD i 0 * eOfNat (2^i)) 0

theorem bitWeight_vertex (z : ℕ) (hz : z < 64) : bitWeight (boolPoint 6 z) = eOfNat (2^z) := by
  have fold (k : ℕ) (f : ℕ → E) :
      (List.range k).foldl (fun s i => s+f i) 0 = ∑ i ∈ range k, f i := by
    induction k with
    | zero => simp
    | succ k ih => simp [List.range_succ,sum_range_succ,ih]
  have weight (i : ℕ) (hi : i < 64) :
      (eqKernel (boolPoint 6 z)).toArray.getD i 0 = if z = i then 1 else 0 := by
    rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,←List.getD_eq_getElem?_getD,
      eqKernel_getD,Whir.Complete.length_boolPoint,ite_eq_left (show i < 2^6 from hi),
      ← Front.eqEval_boolPoint_eqAt,Whir.Complete.length_boolPoint, Complete.eqEval_boolPoint_boolPoint 6 _ _ hz hi]
  rw [bitWeight,fold,Finset.sum_congr rfl (fun i hi =>
    congrArg (· * eOfNat (2^i)) (weight i (mem_range.mp hi)))]
  simp [ite_mul,mem_range.mpr hz]

/-- The θ⁴⁴ coefficient in linearAt, summed over Boolean addresses and bit positions.
    The product on the high address bits selects the Keccak prefix of the full stack. -/
def middleValue (n : StatementTree.Shape) (q : Candidate n) (pt : List E) : E :=
  ∑ x : Fin (2^(16+n.depth)),
    let a := boolPoint (16+n.depth) x
    eqEval pt (a.take pt.length) * prodE ((a.drop pt.length).map (1+·)) *
      ∑ z ∈ range 64, bitE ((q.values.getD x 0).toBitVec.getLsbD z) * bitWeight (boolPoint 6 z)

theorem middleValue_eq (n : StatementTree.Shape) (q : Candidate n) {pt : List E} (hp : pt.length = height n + 6) :
    middleValue n q pt = ∑ a ∈ range (2^(height n+6)), eqAt pt a * ofK (qk n (stack n q) a) := by
  have fit : 0+2^(height n+6) ≤ 2^(16+n.depth) := by
    simp only [Nat.zero_add]
    apply Nat.pow_le_pow_right (by decide)
    unfold height; lia
  rw [middleValue]
  calc
    _ = ∑ x : Fin (2^(16+n.depth)),
        ({variableCount := height n+6,index := 0} : Placement).eqAbove (boolPoint (16+n.depth) x) *
          eqEval pt ((boolPoint (16+n.depth) x).take (height n+6)) * ofK (q.values.getD x 0) := by
      apply sum_congr rfl
      intro x _
      dsimp only
      rw [Finset.sum_congr rfl (fun z hz => congrArg
        (bitE ((q.values.getD x 0).toBitVec.getLsbD z) * ·) (bitWeight_vertex z (mem_range.mp hz)))]
      have e := ofK_ofLane (K.lane (q.values.getD x 0))
      rw [show (∑ z ∈ range 64, bitE ((q.values.getD x 0).toBitVec.getLsbD z) * eOfNat (2^z)) =
        ofK (q.values.getD x 0) from e.symm, hp, zeroSelector, Placement.eqAbove]
      simp [mul_comm]
    _ = _ := by
      rw [Front.sum_placed (dvd_zero _) fit pt hp q]
      apply sum_congr rfl
      intro a ha
      rw [qkAt_zero n q a (lt_of_lt_of_le (mem_range.mp ha) (by simpa using fit))]

end MldsaGkr.Proof.Keccak
