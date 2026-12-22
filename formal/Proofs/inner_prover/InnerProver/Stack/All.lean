import InnerProver.Pack.All
import InnerProver.Sponge.All
import InnerProver.Rpm.All

namespace MldsaGkr.Prover

theorem stack_complete (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (b : Batch n) (hv : ∀ i, valid (b i)) (hc : ∀ i, capped (b i)) :
    Hstack n b :=
  (Sponge.hstack_iff n lo hi b).mpr (Pack.pack_complete n lo hi b hv hc)

theorem complete_B (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (b : Batch n) (hv : ∀ i, valid (b i)) (hc : ∀ i, capped (b i)) :
    guarantee (depth n) (trial Rpm.queryPermutation n (statement b)
      (batchAttempt Rpm.queryPermutation n b referenceFuel)) :=
  complete_A_batch n lo hi b (stack_complete n lo hi b hv hc)

end MldsaGkr.Prover
