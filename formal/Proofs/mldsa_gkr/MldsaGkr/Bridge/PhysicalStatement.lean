import MldsaGkr.Bridge.StatementLeaf
import MldsaGkr.Bridge.StatementHeap

namespace MldsaGkr.Bridge.PhysicalStatement
open StatementTree MldsaGkr.PermutationSpec.Semantics

variable (n : Shape) (g : Records.Stack n.size)

theorem stackBits_stackWord : StatementLeaf.stackBits n (StatementHeap.stackWord n g) = g := by
  funext a
  simp only [StatementLeaf.stackBits, StatementHeap.stackWord, dite_eq_left a.isLt]

theorem term20 (i : Fin n.size) :
    StatementHeap.termState n g i.val 20 =
      SignatureHash.terminal (StatementHeap.stackWord n g) (StatementLeaf.position n i) 20 := by
  unfold StatementHeap.termState
  apply congrArg (fun pos => SignatureHash.terminal (StatementHeap.stackWord n g) pos 20)
  exact Fin.ext (StatementHeap.position_on_heap n i.val i.isLt)

theorem digest_readers (s : KeccakState) :
    StatementHeap.digestBytes (fun l => s[l]!) = StatementLeaf.digestBytes s := rfl

theorem leafInterface (cap : n.size ≤ 2^24)
    (leaf : ∀ i, StatementLeaf.LeafWiring n (StatementHeap.stackWord n g) i) :
    StatementHeap.LeafInterface n g := by
  intro i
  rw [term20, digest_readers]
  simpa only [stackBits_stackWord] using
    StatementLeaf.committed_leaf_digest n (StatementHeap.stackWord n g) i cap (leaf i)

theorem digest_of_wiring (cap : n.size ≤ 2^24) (D : Digest) (out : Fin n.size → KeccakState)
    (leaf : ∀ i, StatementLeaf.LeafWiring n (StatementHeap.stackWord n g) i)
    (heap : StatementHeap.Wiring n g out) (publicWords : StatementHeap.DigestLane n g D) :
    D = digest keccak256 n (decodedRows n g) :=
  StatementHeap.committed_statement_digest n g cap D out heap (leafInterface n g cap leaf) publicWords

end MldsaGkr.Bridge.PhysicalStatement
