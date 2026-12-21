import MldsaGkr.Soundness.SetsFull.FixedTable

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Bridge.StatementTree (Count)
open Proof.Interactive (accBad)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound OracleComp OracleSpec
open scoped ENNReal
theorem fixed_table_interactive (p : Params) (hp : Wide p) (n : Count) (x : Verifier.Digest) (σ : Proof.Interactive.Strategy) :
    ∀ G ∈ fixedGoals p hp n, accBad σ (G x) [] (Verifier.Sets.innerProgram (variant p hp) n.val n.depth x) ≤
      Verifier.rawError (SetsRom.S p hp n.depth) := by
  rw [goals_eq, ← SetsRom.fixed_table_program p hp (reference_size n)]
  intro G mem
  apply interactive_sound p hp (reference_tag p hp n) x σ
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp

end MldsaGkr.Soundness.SetsFull
