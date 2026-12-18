import MldsaGkr.Proof.Keccak.Spec
import MldsaGkr.Proof.Keccak.Shape
import LeanVM.Protocol.EndToEnd.Front.RingFidelity

namespace MldsaGkr.Proof.Keccak
open MldsaGkr.Bridge
open StatementTree (Shape)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.KeccakGkr Finset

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

end MldsaGkr.Proof.Keccak
