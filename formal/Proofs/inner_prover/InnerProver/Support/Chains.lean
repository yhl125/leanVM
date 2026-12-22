import MldsaGkr.Bridge.Permutation

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec MldsaGkr.PermutationSpec.Protocol.KeccakGkr

-- The permutation theorem is independent of the number of physical slots.
theorem joined (a : KeccakState) : roundsFrom 12 12 (roundsFrom 0 12 a) = keccakF1600 a := by
  let f (w : Nat) := if w/128 < 25 then a[w/128]! else (roundsFrom 0 12 a)[w/128-25]!
  have at0 : Permutation.committedState (p := 0) f 0 0 0 = a := by
    apply Vector.ext
    intro l hl
    simp [Permutation.committedState, f]
  have at1 : Permutation.committedState (p := 0) f 0 0 1 = roundsFrom 0 12 a := by
    apply Vector.ext
    intro l hl
    simp [Permutation.committedState, f]
  exact (Permutation.permutation_eq_firstFamily (p := 0) f 0 0 _
    (at1.trans (congrArg _ at0.symm)) (congrArg _ at1.symm)).trans (congrArg _ at0)

end MldsaGkr.Bridge.Sets
