import MldsaGkr.Proof.Protocol.PlainRounds
import MldsaGkr.Proof.Protocol.Physical.RowBounds
import MldsaGkr.Proof.Protocol.Physical.LinearRounds

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Bridge.Sets (Stack)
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

def rowRoundSpec (v : Profiles.Variant) {p : Nat} (carry : Prop) (pr : Row.Prior v E p) (g : Stack (2^p))
    (τ : Fin (Row.dim v p) → E) (α : E) (i : Fin (Row.dim v p)) (pre : Fin i.val → E)
    (c c₀ c₂ c₃ c₄ : E) :
    let q := RowConstraints.honestRound (Row.row_table_poly v pr g τ α) i pre
    Spec sampleChallenge (fun _ => carry ∨ c ≠ q.eval 0 + q.eval 1)
      (fun r _ => carry ∨ polyEval [c₀,c+sumE [c₂,c₃,c₄],c₂,c₃,c₄] r ≠ q.eval r)
      εmsg (rawError 4) 0 := by
  dsimp only
  apply agreementSpec
  intro hw
  apply (Finset.card_le_card _).trans (RowConstraints.honest_round_bad_le hw
    (RowConstraints.received_endpoints c c₀ c₂ c₃ c₄) (Sumcheck.powers_degree _)
    (Row.row_poly_degree_le v pr g τ α i))
  intro x hx
  simpa only [Finset.mem_filter, row_message] using hx

private theorem linear_message (c c₀ c₂ r : E) :
    polyEval [c₀, c+sumE [c₂], c₂] r = (LinearConsistency.quadratic c c₀ c₂).eval r := by
  simp [polyEval, sumE, LinearConsistency.quadratic, Sumcheck.powers_eval, Fin.sum_univ_succ]
  ring

private theorem quadratic_endpoints (c a b : E) :
    (LinearConsistency.quadratic c a b).eval 0 + (LinearConsistency.quadratic c a b).eval 1 = c := by
  simp [LinearConsistency.quadratic, Sumcheck.powers_eval, Fin.sum_univ_succ, add_left_comm, add_comm,
    CharTwo.add_self_eq_zero]

def linearRoundSpec {p : Nat} (carry : Prop) (g : Stack (2^p))
    (Ω : TerminalDraw.Bits (Linear.roundCount p) → E) (i : Fin (Linear.roundCount p))
    (pre : Fin i.val → E) (c c₀ c₂ : E) :
    let q := RowConstraints.honestRound (Linear.productPoly g Ω) i pre
    Spec sampleChallenge (fun _ => carry ∨ c ≠ q.eval 0 + q.eval 1)
      (fun r _ => carry ∨ polyEval [c₀,c+sumE [c₂],c₂] r ≠ q.eval r)
      εmsg (rawError 2) 0 := by
  dsimp only
  apply agreementSpec
  intro hw
  apply (Finset.card_le_card _).trans (RowConstraints.honest_round_bad_le hw
    (quadratic_endpoints c c₀ c₂) (Sumcheck.powers_degree _) ((MvPolynomial.degreeOf_mul_le ..).trans
      (Nat.add_le_add (RowConstraints.degree_interpolate_one ..)
        (RowConstraints.degree_interpolate_one ..))))
  intro x hx
  simpa only [Finset.mem_filter, linear_message] using hx

end
end MldsaGkr.Proof.Protocol.Physical
