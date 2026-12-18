import MldsaGkr.Verifier.Premises

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open VerifierProgram
open scoped ENNReal Classical
noncomputable section

theorem raw_le {n : Nat} (h : n ≤ 2^64) : rawError n ≤ εmsg := by
  simpa [rawError] using LeanVM.Protocol.EndToEnd.Sound.discount_le 0 n h

theorem raw_add (n m : Nat) : rawError n + rawError m = rawError (n+m) := by
  simp [rawError,div_eq_mul_inv,add_mul]

def sampleCountTail (pre : Prop) (post : E → Prop) (d : Nat) (T : ℝ≥0∞)
    (bound : pre → (Finset.univ.filter (fun x => ¬ post x)).card ≤ d) :
    Spec sampleChallenge (fun _ => pre) (fun x _ => post x) εmsg (rawError d + T) T := by
  apply Spec.sampleE (rawError d)
  intro _ hp
  rw [rawError, ENNReal.div_eq_inv_mul]
  gcongr
  exact_mod_cast bound hp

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
