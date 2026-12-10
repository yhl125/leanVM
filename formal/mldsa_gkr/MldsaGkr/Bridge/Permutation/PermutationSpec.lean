module

public import LeanVM.Protocol.Keccak.Bits
public import Mathlib.Tactic.IntervalCases

/-! The permutation bridge uses leanVM's round function and its lane lemmas. -/

@[expose] public section

namespace MldsaGkr.PermutationSpec.Parameters
export LeanVM.Parameters (keccakRC keccakRho keccakPi)
end MldsaGkr.PermutationSpec.Parameters

namespace MldsaGkr.PermutationSpec.Semantics
export LeanVM.Semantics (KeccakState keccakF1600)
namespace Keccak
export LeanVM.Semantics.Keccak (lane rot round)
end Keccak
end MldsaGkr.PermutationSpec.Semantics

namespace MldsaGkr.PermutationSpec.Protocol.KeccakGkr
export LeanVM.Protocol.KeccakGkr (lane_eq piInv piInv_lt keccakPi_piInv piInv_keccakPi roundsFrom)
namespace Stage
export LeanVM.Protocol.KeccakGkr.Stage
  (colV theta rhoPi chi iota round_eq foldl_set_miss foldl_set_hit lane_rhoPi)
end Stage
end MldsaGkr.PermutationSpec.Protocol.KeccakGkr
