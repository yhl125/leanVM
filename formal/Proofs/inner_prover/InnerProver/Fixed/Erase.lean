import InnerProver.Fixed.Chain

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open MldsaGkr.Verifier (GadgetClaim)

variable {h t inputs n : Nat} {α : Type}

/-- The same descent with no collection of points. -/
def plain (B : Predecessor (High h t) inputs) :
    {m : Nat} → Circuit inputs m → GadgetClaim → Script GadgetClaim
  | _, .input, c => .ret c
  | _, .fixed prev L, c => (layer L (prev.eval B) c).bind (plain B prev)
  | _, .select prev, c => (slots (prev.eval B) c).bind (plain B prev)

theorem erase_chain (B : Predecessor (High h t) inputs) (C : Circuit inputs n)
    (c : GadgetClaim) (next : GadgetClaim → Script α) :
    (chain B C c).bind (fun a => next a.1) = (plain B C c).bind next := by
  induction C generalizing c with
  | input => rw [chain_input, plain]; rfl
  | fixed prev L ih =>
    rw [chain_fixed, plain]
    simp only [Script.bind_eq, Script.bind_assoc, Script.pure_eq, Script.ret_bind, ih]
  | select prev ih =>
    rw [chain_select, plain]
    simp only [Script.bind_eq, Script.bind_assoc, ih]

/-- Even computing a flag and then forgetting it gives literal script
equality, so every scalar, absorb, sample and emitted byte is preserved. -/
theorem erase_flag (B : Predecessor (High h t) inputs) (C : Circuit inputs n)
    (c : GadgetClaim) (flag : List (List E) → Bool) (next : GadgetClaim → Script α) :
    ((chain B C c).bind fun a => Script.ret (a.1, flag a.2)).bind (fun a => next a.1) =
      (plain B C c).bind next := by
  rw [Script.bind_assoc]
  exact erase_chain B C c next

end MldsaGkr.Prover.Fixed
