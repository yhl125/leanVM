import InnerProver.Pack.Stack
import InnerProver.Pack.Terminals

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows

open Bridge.InnerRelation (BFTables PWTable)

/-- The five non-Keccak views of good_views on the generated stack. -/
theorem pack_complete (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24)
    (b : Batch n) (hv : ∀ i, valid (b i)) (hc : ∀ i, capped (b i)) :
    ∃ g, buildStack n b = some g ∧ BFTables g ∧ PWTable g ∧
      (∀ i t, CubeRows g i t) ∧ (∀ i f, Equations g i f) ∧ Reduction.ProductShift.TaggedEqual g := by
  obtain ⟨g,built,layout⟩ := build_layout n lo hi b hv hc
  have h : Realized g := fun i => ⟨item b i.val,layout i⟩
  exact ⟨g,built,h.bf,h.pw,h.cubes,h.pins,h.tags⟩

end MldsaGkr.Prover.Pack
