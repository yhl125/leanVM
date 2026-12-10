import MldsaGkr.Bridge.StatementTree.Encoding
import MldsaGkr.Bridge.Permutation.PermutationSpec

namespace MldsaGkr.Bridge.StatementTree
open MldsaGkr.PermutationSpec.Semantics

/-- Byte sponge, using its 24-round permutation. -/
def keccak256 (input : Wire) : Digest := Id.run do
  let zeros := 136 - input.size % 136
  let mut padded := (input ++ Array.replicate zeros 0).set! input.size 1
  let last := padded.size - 1
  padded := padded.set! last (padded[last]! ^^^ 0x80)
  let mut state : KeccakState := Vector.replicate 25 0
  for block in [:padded.size / 136] do
    for lane in [:17] do
      let mut word : UInt64 := 0
      for j in [:8] do
        let byte := padded[136*block + 8*lane + j]!
        word := word ||| (byte.toUInt64 <<< (8*j).toUInt64)
      state := state.setIfInBounds lane (state[lane]! ^^^ word)
    state := keccakF1600 state
  return Vector.ofFn fun i =>
    (state[i.val/8]! >>> (8*(i.val%8)).toUInt64).toUInt8

end MldsaGkr.Bridge.StatementTree
