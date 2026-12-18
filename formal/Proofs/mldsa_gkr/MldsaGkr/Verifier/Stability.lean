import MldsaGkr.Verifier.Commitments
namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open MldsaGkr.Bridge.StatementTree (Count)

theorem startOnRun {h : List Ev} {p : Nat} (_lo : 4 ≤ p) (_hi : p ≤ 12)
    (_hp : h.map EvOp <+: programOps p) : pointStart (16+p) h = 5 := rfl

end MldsaGkr.Verifier
