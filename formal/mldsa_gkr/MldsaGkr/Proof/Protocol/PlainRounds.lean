import MldsaGkr.Proof.Protocol.Sampling
import MldsaGkr.Reduction.RowConstraints.Joint
import MldsaGkr.Reduction.LinearConsistency

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open VerifierProgram
open scoped ENNReal Classical
noncomputable section

private theorem row_message (c c₀ c₂ c₃ c₄ r : E) :
    polyEval [c₀, c + sumE [c₂,c₃,c₄],c₂,c₃,c₄] r =
      (RowConstraints.received c c₀ c₂ c₃ c₄).eval r := by
  simp [polyEval, sumE, RowConstraints.received, Sumcheck.powers_eval, Fin.sum_univ_succ]
  ring

def rowRoundSpec {p : Nat} (carry : Prop) (pr : RowConstraints.Prior E p) (g : Stack (2^p))
    (τ : Fin (RowConstraints.dim p) → E) (α : E) (i : Fin (RowConstraints.dim p)) (pre : Fin i.val → E)
    (c c₀ c₂ c₃ c₄ : E) :
    let q := RowConstraints.honestRound (RowConstraints.row_table_poly pr g τ α) i pre
    Spec sampleChallenge (fun _ => carry ∨ c ≠ q.eval 0 + q.eval 1)
      (fun r _ => carry ∨ polyEval [c₀,c+sumE [c₂,c₃,c₄],c₂,c₃,c₄] r ≠ q.eval r)
      εmsg (rawError 4) 0 := by
  dsimp only
  apply agreementSpec
  intro hw
  apply (Finset.card_le_card _).trans (RowConstraints.rowConstraints_round_bad_le pr g τ α i pre c c₀ c₂ c₃ c₄ hw)
  intro x hx
  simpa only [Finset.mem_filter, row_message] using hx

private theorem linear_message (c c₀ c₂ r : E) :
    polyEval [c₀, c+sumE [c₂], c₂] r = (LinearConsistency.quadratic c c₀ c₂).eval r := by
  simp [polyEval, sumE, LinearConsistency.quadratic, Sumcheck.powers_eval, Fin.sum_univ_succ]
  ring

def linearRoundSpec {p : Nat} (carry : Prop) (g : Stack (2^p))
    (Ω : TerminalDraw.Bits (LinearConsistency.roundCount p) → E) (i : Fin (LinearConsistency.roundCount p))
    (pre : Fin i.val → E) (c c₀ c₂ : E) :
    let q := RowConstraints.honestRound (LinearConsistency.productPoly g Ω) i pre
    Spec sampleChallenge (fun _ => carry ∨ c ≠ q.eval 0 + q.eval 1)
      (fun r _ => carry ∨ polyEval [c₀,c+sumE [c₂],c₂] r ≠ q.eval r)
      εmsg (rawError 2) 0 := by
  dsimp only
  apply agreementSpec
  intro hw
  apply (Finset.card_le_card _).trans (LinearConsistency.linearConsistency_round_bad_le g Ω i pre c c₀ c₂ hw)
  intro x hx
  simpa only [Finset.mem_filter, linear_message] using hx

end
end MldsaGkr.Proof.Protocol
