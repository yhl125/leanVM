import MldsaGkr.Proof.Protocol.Physical.RingClaims

namespace MldsaGkr.Proof.Protocol.Physical

open MldsaGkr.Bridge.StatementTree (Count)
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (slices)
open Verifier.Sets
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd.Front

/-- The pending claims after linear consistency, on the selected column. -/
def finalDoom (p : Params) (hp : Wide p) (n : Subject (variant p hp)) (h : List Ev) (ra rb : List E) (sa sb : Fin 64 → E) :=
  ∀ q, n.winner h = some q →
    ¬ (slices (n.depth+11) ra q = sa ∧ slices (laneHeight (variant p hp) n.depth) rb q = sb ∧
      ∃ z y, n.point h = some z ∧ n.answer h = some y ∧
        stackAt q (List.ofFn z) = y)

end MldsaGkr.Proof.Protocol.Physical
