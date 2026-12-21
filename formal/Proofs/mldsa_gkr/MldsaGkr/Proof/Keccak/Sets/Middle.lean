import MldsaGkr.Proof.Keccak.Sets.Spec
import MldsaGkr.Proof.Keccak.Sets.Shape
import MldsaGkr.Proof.Keccak.Middle

namespace MldsaGkr.Proof.Keccak.Sets
open MldsaGkr.Bridge
open LeanVM.Parameters LeanVM.Protocol.EndToEnd

theorem qkAt_zero (n : StatementTree.Shape) (q : Verifier.Sets.Candidate n) (a : ℕ) (ha : a < 2^(17+n.depth)) :
    Front.qkAt 0 q a = qk n (Verifier.Sets.stack n q) a := by
  have hs : 2^(17+n.depth) = 2^n.depth*131072 := by rw [pow_add,Nat.mul_comm]; rfl
  delta Front.qkAt qk Verifier.Sets.stack
  simp only [Nat.zero_add, dite_eq_left (ha.trans_eq hs),
    Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem (show a < q.values.toArray.size by simpa using ha),
    Option.getD_some]
  rfl

/-- Each digest word is the little-endian packing of its eight public bytes. -/
theorem digest_lane (d : Verifier.Digest) (j : Fin 4) :
    StatementHeap.packLE (fun z => (Verifier.innerBytes d)[8*j.val+z]!) = d[j] := by
  change StatementLeaf.packLE _ = _
  rw [← StatementLeaf.pack_octets d[j]]
  apply StatementLeaf.pack_congr
  intro z hz
  have idx : 8*j.val + z < 32 := by have := j.isLt; omega
  rw [getElem!_pos (Verifier.innerBytes d) _ idx]
  delta Verifier.innerBytes
  simp only [Vector.getElem_ofFn]
  have div : (8*j.val+z)/8 = j.val := by omega
  have rem : (8*j.val+z)%8 = z := by omega
  rw [div,rem,getElem!_pos d _ j.isLt]
  generalize d[j.val] = w
  interval_cases z <;> apply UInt8.toBitVec_inj.mp <;> rfl

end MldsaGkr.Proof.Keccak.Sets
