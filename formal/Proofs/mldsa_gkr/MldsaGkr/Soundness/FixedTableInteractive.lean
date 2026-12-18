import MldsaGkr.Soundness.FixedTable
import MldsaGkr.Soundness.Interactive

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Interactive
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open scoped ENNReal

theorem fixed_table_interactive (n : Count) (d : Verifier.Digest) (σ : Interactive.Strategy) :
    let s := generated n.depth
    ∀ G ∈ [innerGoodRun n n.depth, goodCand n],
      accBad σ (G d) [] (innerProgram n.val n.depth d) ≤ rawError (S s s.ℓ₀) := by
  dsimp only
  intro G mem
  rw [← fixed_table_program n.positive n.bounded]
  have hs := fixed_table_checked n
  have hh := (n : HeaderShape).header
  exact interactive_root (C := fixedGoalCert n mem d) (cert_charge hh hs) (cert_start hh hs) hs σ

end MldsaGkr
