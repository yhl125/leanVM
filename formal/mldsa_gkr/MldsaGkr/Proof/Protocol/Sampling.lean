import MldsaGkr.Verifier.Premises

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open VerifierProgram
open scoped ENNReal Classical
noncomputable section

theorem positive_work {k : Nat} (h : 8 < k) : grindingBits k ≠ 0 := by
  intro hz
  have he := le_two_pow_grindingBits k
  rw [hz] at he
  exact (Nat.not_le_of_lt h) he

/-- Count the challenges that lose the pending claim, with zero follower lead. -/
def sampleCount (pre : Prop) (post : E → Prop) (d : Nat)
    (bound : pre → (Finset.univ.filter (fun x => ¬ post x)).card ≤ d) :
    Spec sampleChallenge (fun _ => pre) (fun x _ => post x) εmsg (rawError d) 0 := by
  apply (Spec.sampleE (T := 0) (rawError d) _).mono (fun _ h => h) (fun _ _ h => h)
    le_rfl (by simp) le_rfl
  intro _ hp
  rw [rawError, ENNReal.div_eq_inv_mul]
  gcongr
  exact_mod_cast bound hp

def agreementSpec (carry wrong : Prop) (claim truth : E → E) (d : Nat)
    (bound : wrong → (Finset.univ.filter (fun x => claim x = truth x)).card ≤ d) :
    Spec sampleChallenge (fun _ => carry ∨ wrong) (fun x _ => carry ∨ claim x ≠ truth x)
      εmsg (rawError d) 0 := by
  apply sampleCount
  rintro (hc | hw)
  · simp [hc]
  · apply (Finset.card_le_card _).trans (bound hw)
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Classical.byContradiction fun hn => hx (Or.inr hn)

end
end MldsaGkr.Proof.Protocol
