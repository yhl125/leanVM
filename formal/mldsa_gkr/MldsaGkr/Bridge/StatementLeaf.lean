import MldsaGkr.Bridge.StatementLeaf.Encoding

namespace MldsaGkr.Bridge.StatementLeaf
open StatementTree SignatureHash MldsaGkr.PermutationSpec.Semantics MldsaGkr.PermutationSpec.Protocol.KeccakGkr

variable (n : Shape) (stack : Nat → UInt64) (i : Fin n.size)

abbrev LeafWiring := Chain stack (position n i) 20 11 (block n stack i)
  (terminal stack (position n i) 20)

private theorem joined (s : KeccakState) :
    roundsFrom 12 12 (roundsFrom 0 12 s) = keccakF1600 s := by
  unfold roundsFrom keccakF1600
  rw [← List.foldl_append]
  rfl

/-- Little-endian digest of the committed leaf terminal at any padded-batch position. -/
theorem committed_leaf_digest (cap : n.size ≤ 2^24) (wire : LeafWiring n stack i) :
    digestBytes (SignatureHash.terminal stack (position n i) 20) =
      StatementTree.keccak256 (leaves n (decodedRows n (stackBits n stack)) i.val) := by
  let a := pad (input n stack i)
  change _ = keccak256 (input n stack i)
  rw [keccak_eq, pad_size _ (input_size ..)]
  apply congrArg digestBytes
  symm
  apply wire.fold (by decide) keccakF1600 (absorb a)
  · intro b hb
    rw [outAt, wire.first b hb, joined]
  intro s b hb l
  rw [absorb_lane, block_data n cap stack i _ _ hb]

end MldsaGkr.Bridge.StatementLeaf
