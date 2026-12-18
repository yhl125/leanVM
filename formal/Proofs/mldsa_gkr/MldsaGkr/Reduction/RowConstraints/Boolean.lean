import MldsaGkr.Reduction.RowConstraints.Templates

namespace MldsaGkr.Reduction.RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Rows

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000 in
/-- A definitional cross-check with the exact Boolean program in CubeRows.
The shape of a template is independent of the supplied bits. -/
theorem entries_bit (t : Table) (c u : ℕ → Bool) :
    ((template t c u).residuals (wires c t.primary t.gates)).map Prod.fst =
      some ((entries t).map (Wire.bit c u)) := by
  cases t <;> cbv

theorem rowAt_iff {P : ℕ} (g : MldsaGkr.Bridge.Records.Stack P) (i : Fin P) (t : Table) (r : ℕ) :
    RowAt g i t r ↔ ∀ w ∈ entries t, w.bit (rowCol g i t r) (publicBit t r) = false := by
  unfold RowAt
  rw [pointwise_checks, entries_bit]
  simp

end MldsaGkr.Reduction.RowConstraints
