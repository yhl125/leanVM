import MldsaGkr.Security128.Sets.Outer.Prices
import MldsaGkr.Security128.Outer.Ladder
import MldsaGkr.Contraction.Sets.Edges

namespace MldsaGkr.Security128.Sets.Outer

open LeanVM.Parameters LeanVM.Protocol.Verifier
open MldsaGkr.Security128.Outer MldsaGkr.Contraction.Sets

def CertifiedShape (μ R : ℕ) : Prop :=
  Whir.Admissible μ R ∧ shapeOK μ R = true ∧
  (∃ cfg, Whir.ladder μ R = some cfg ∧ chainChecks μ (certsOf μ R) cfg = true) ∧
  listMax₀ μ R ≤ 254 ∧ (maxStackedClaims + 1) * listMax₀ μ R ≤ 2^64 ∧
  roundListSum μ R ≤ 2^19

theorem ladder {μ R : ℕ} (h : Whir.Admissible μ R) : CertifiedShape μ R :=
  ⟨h,(prices h).1,shape_chain (prices h).1,(prices h).2.2,lambda_row h,roundListSum_le h⟩

theorem child_ladder {g : Program} {a : Node} {c : Child} (e : CheckedEdge g a c) :
    announcedLayoutAndRate g.image.bytecode c.proof = some (c.layout,c.rate) ∧
    c.layout.logBytecode = 21 ∧ CertifiedShape c.layout.stackLog c.rate :=
  ⟨by rw [← e.image]; exact e.layout,e.shape.1,ladder ((target.1 _ _).mpr e.shape.2)⟩

end MldsaGkr.Security128.Sets.Outer
