import MldsaGkr.Verifier.Front
import MldsaGkr.Commitments
import MldsaGkr.Reduction.FixedProjection.Rmfe
import LeanVM.Protocol.EndToEnd.Sound.Moves

namespace MldsaGkr.Verifier

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound

def pinE_embed : BitVec 64 ↪ E where
  toFun w := ofK (K.ofLane ⟨w⟩)
  inj' := by
    intro a b h
    exact congrArg K.toBitVec (ofK_injective h)

theorem pinE_embed_eq (w : BitVec 64) : pinE_embed w = ofK (K.ofBits w.toNat) := by
  change ofK (K.ofLane ⟨w⟩) = _
  simp [K.ofBits]

theorem rmfe_tables_eq :
    MldsaGkr.Reduction.FixedProjection.embedLit = rmfeEmbed ∧
    MldsaGkr.Reduction.FixedProjection.projectLit = rmfeProject := by decide

abbrev rootFrag (p : Nat) := commitStack (16 + p) 1 (rootRowWords 6)
end MldsaGkr.Verifier
