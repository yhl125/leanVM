import MldsaGkr.Contraction.Sets.Ports

namespace MldsaGkr.Contraction.Sets

/-- All butterfly families enter the same mask table between layers five and three. -/
theorem selector_widths (l : Lane) :
    width l ⟨false,5⟩ = 234 ∧ (gates l ⟨false,3⟩).length = 227 ∧
    Verifier.Sets.Data.slotOrder = (List.range 1024).map slotBin := by
  exact ⟨by rcases l with _|(_|_) <;> rfl, by rcases l with _|(_|_) <;> rfl, slot_order⟩

theorem selector_tables :
    Verifier.Sets.Data.fixed = Verifier.Data.fixed ∧
    Verifier.Sets.Data.selectionColumns = Verifier.Data.selectionColumns :=
  ⟨rfl,rfl⟩

end MldsaGkr.Contraction.Sets
