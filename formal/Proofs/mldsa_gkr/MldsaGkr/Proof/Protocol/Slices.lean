import MldsaGkr.Proof.Protocol.Product
import MldsaGkr.Proof.Keccak.Middle
import MldsaGkr.Reduction.LinearConsistency

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction TerminalDraw
open MldsaGkr.Bridge.StatementTree (Count)
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front
open Finset
noncomputable section

/-- The first coordinate of the equality kernel indexes adjacent stack entries. -/
theorem weight_eqAt {m : Nat} (r : Fin m → E) (b : Bits m) :
    weight r b = eqAt (List.ofFn r) (address m b) := by
  induction m with
  | zero => simp [weight]
  | succ m ih =>
    have addr : (address (m+1) b).val = (if b 0 then 1 else 0) +
        2*(address m (fun i => b i.succ)).val := by
      simp only [address_val, Fin.sum_univ_succ, Fin.val_zero, pow_zero, Fin.val_succ,
        pow_succ', Finset.mul_sum, mul_ite, mul_zero]
    rw [weight, Fin.prod_univ_succ, List.ofFn_succ, eqAt_cons, addr]
    change _ * weight (fun i => r i.succ) (fun i => b i.succ) = _
    rw [ih]
    cases hb : b 0 <;> simp [CharTwo.neg_eq, sub_eq_add_neg, Nat.add_mul_div_left,
      Nat.add_mul_mod_self_left]

theorem linear_slice (n : Verifier.Subject) (q : Keccak.Candidate n)
    (r : Fin (LinearConsistency.wordDim n.depth) → E) (k : Fin 64) :
    LinearConsistency.slice (selectedStack n q) r k =
      slices (n.depth+10) (List.ofFn r) q k := by
  rw [LinearConsistency.slice, Sumcheck.eval_interpolate]
  simp only [Function.comp_id, weight_eqAt, LinearConsistency.sliceBit]
  rw [← (address _).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  unfold slices sliceExt
  rw [show n.depth+10+6 = LinearConsistency.wordDim n.depth by unfold LinearConsistency.wordDim; lia,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  change FixedProjection.bitE (((q.values.get _).toBitVec).getLsbD k) = _
  have hi : i.val < q.values.toArray.size := by simp
  simp only [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  rfl

theorem keccak_slices (n : Verifier.Subject) (q : Keccak.Candidate n) (r : List E)
    (hr : r.length = n.depth+13) (s : Fin 64 → E) :
    slicesTrue (Keccak.height n) (Keccak.qk n (Keccak.stack n q)) r (List.ofFn s) ↔
      slices (n.depth+7) r q = s := by
  have height : Keccak.height n + 6 = n.depth+13 := by change n.depth+7+6 = n.depth+13; lia
  have word (a : Nat) (ha : a < 2^(Keccak.height n+6)) :
      Keccak.qk n (Keccak.stack n q) a = q.values.getD a 0 := by
    rw [← Keccak.qkAt_zero n q a (ha.trans_le (Nat.pow_le_pow_right (by decide) (by change n.depth+7+6 ≤ 16+n.depth; lia)))]
    simp [qkAt, Vector.getD, Array.getD_eq_getD_getElem?]
  have data (k : Nat) (hk : k < 64) : (List.ofFn s).getD k 0 = s ⟨k,hk⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hk)]
    exact List.getElem_ofFn ..
  have rhs (k : Fin 64) : slices (n.depth+7) r q k =
      ∑ x ∈ range (2^(Keccak.height n+6)), eqAt r x * bitE ((Keccak.qk n (Keccak.stack n q) x).toBitVec.getLsbD k) := by
    unfold slices sliceExt
    apply sum_congr rfl
    intro a ha
    rw [word a (mem_range.mp ha)]
  constructor
  · rintro ⟨_,_,h⟩
    funext k
    exact (rhs k).trans ((h k k.isLt).symm.trans (data k k.isLt))
  · intro h
    refine ⟨hr.trans height.symm, List.length_ofFn, fun k hk => ?_⟩
    exact (data k hk).trans ((congrFun h ⟨k,hk⟩).symm.trans (rhs ⟨k,hk⟩))

end
end MldsaGkr.Proof.Protocol
