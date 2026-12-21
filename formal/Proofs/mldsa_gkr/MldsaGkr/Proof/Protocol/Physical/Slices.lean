import MldsaGkr.Proof.Protocol.Physical.LinearRounds
import MldsaGkr.Proof.Protocol.Physical.Product
import MldsaGkr.Proof.Protocol.Slices
import MldsaGkr.Proof.Keccak.Sets.Middle

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Reduction TerminalDraw
open MldsaGkr.Bridge.StatementTree (Count)
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (slices)
open Verifier.Sets
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front
open Finset
noncomputable section

variable (p : Params) (hp : Wide p)

theorem linear_slice (n : Subject (variant p hp)) (q : Candidate n.toHeaderShape.toShape)
    (r : Fin (Linear.wordDim n.depth) → E) (k : Fin 64) :
    Linear.slice (selectedStack p hp n q) r k =
      slices (n.depth+11) (List.ofFn r) q k := by
  rw [Linear.slice, Sumcheck.eval_interpolate]
  simp only [Function.comp_id, weight_eqAt, Linear.sliceBit]
  rw [← (address _).symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  delta slices sliceExt
  rw [show n.depth+11+6 = Linear.wordDim n.depth by unfold Linear.wordDim; lia,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  change FixedProjection.bitE (((q.values.get _).toBitVec).getLsbD k) = _
  have hi : i.val < q.values.toArray.size := by simp
  simp only [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  rfl

theorem keccak_slices (n : Subject (variant p hp)) (q : Candidate n.toHeaderShape.toShape) (r : List E)
    (hr : r.length = laneHeight (variant p hp) n.depth+6) (s : Fin 64 → E) :
    slicesTrue (laneHeight (variant p hp) n.depth) (Keccak.Sets.qk n.toHeaderShape.toShape (selectedStack p hp n q)) r (List.ofFn s) ↔
      slices (laneHeight (variant p hp) n.depth) r q = s := by
  have height : laneHeight (variant p hp) n.depth+6 ≤ 17+n.depth := by
    have h : (Profiles.layout (variant p hp)).keccakLog ≤ 9 := by rcases hp with rfl|rfl <;> decide
    delta laneHeight
    omega
  have word (a : Nat) (ha : a < 2^(laneHeight (variant p hp) n.depth+6)) :
      Keccak.Sets.qk n.toHeaderShape.toShape (selectedStack p hp n q) a = q.values.getD a 0 := by
    rw [← Keccak.Sets.qkAt_zero _ q a (ha.trans_le (Nat.pow_le_pow_right (by decide) height))]
    simp [qkAt, Vector.getD, Array.getD_eq_getD_getElem?]
  have data (k : Nat) (hk : k < 64) : (List.ofFn s).getD k 0 = s ⟨k,hk⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hk)]
    exact List.getElem_ofFn ..
  have rhs (k : Fin 64) : slices (laneHeight (variant p hp) n.depth) r q k =
      ∑ x ∈ range (2^(laneHeight (variant p hp) n.depth+6)), eqAt r x * bitE ((Keccak.Sets.qk n.toHeaderShape.toShape (selectedStack p hp n q) x).toBitVec.getLsbD k) := by
    delta slices sliceExt
    apply sum_congr rfl
    intro a ha
    rw [word a (mem_range.mp ha)]
  constructor
  · rintro ⟨_,_,h⟩
    funext k
    exact (rhs k).trans ((h k k.isLt).symm.trans (data k k.isLt))
  · intro h
    refine ⟨hr, List.length_ofFn, fun k hk => ?_⟩
    exact (data k hk).trans ((congrFun h ⟨k,hk⟩).symm.trans (rhs ⟨k,hk⟩))

end
end MldsaGkr.Proof.Protocol.Physical
