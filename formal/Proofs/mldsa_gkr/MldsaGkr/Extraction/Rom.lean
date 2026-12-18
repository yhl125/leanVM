import MldsaGkr.Extraction.LiftBound

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

noncomputable def romStepC {α : Type} (V : α → OracleComp KeccakCalls Bool) (p : α × KeccakCalls.QueryCache) :
    ProbComp ((α × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) :=
  (fun r ↦ ((p.1, r.1), r.2, p.2)) <$> (simulateQ KeccakCalls.randomOracle (V p.1)).run p.2

theorem experiment_cache {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) :
    (simulateQ KeccakCalls.randomOracle A).run ∅ >>= romStepC V =
      (fun w ↦ ((w.1.1, w.2.1), cacheOf w.2.2, cacheOf w.1.2)) <$> logged2 A V := by
  simp only [romStepC, logged2, ← map_run_simulateQ_loggedRO_nil, bind_map_left, map_bind, Functor.map_map]
  refine bind_congr fun p ↦ ?_
  rw [← map_run_simulateQ_loggedRO, Functor.map_map]

theorem innerExtract_rom (D : ExactDecoder) (n : Count) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (Proof.Rom.familyVerifier n.val n.depth)}[BreaksIn D n z] ≤ epsRomIn n Q := by
  rw [experiment_cache, prEvent_map]
  have h := Scheduled.innerExtract_logged2 D n.val (Scheduled.legacy_tag n) A Q hA
  rw [Scheduled.fixed_family] at h
  simp only [Scheduled.fixed_good,
    Scheduled.fixed_extractor (depth_ge n.val) (fixed_table_depth n.bounded)] at h
  exact h.trans (Scheduled.legacy_exact n Q)

end MldsaGkr.Extraction
