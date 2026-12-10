import MldsaGkr.Proof.Opening.Claims
import MldsaGkr.Verifier.Subject

namespace MldsaGkr.Proof.Protocol

open MldsaGkr.Bridge.StatementTree (Count)
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front

/-- The pending claims after linear consistency, on the selected column. -/
def finalDoom (n : Verifier.Subject) (h : List Ev) (ra rb : List E) (sa sb : Fin 64 → E) :=
  ∀ q, n.winner h = some q →
    ¬ (slices (n.depth+10) ra q = sa ∧ slices (n.depth+7) rb q = sb ∧
      ∃ z y, n.point h = some z ∧ n.answer h = some y ∧
        stackAt q (List.ofFn z) = y)

end MldsaGkr.Proof.Protocol
