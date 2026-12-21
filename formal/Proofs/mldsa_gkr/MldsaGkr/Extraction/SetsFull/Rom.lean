import MldsaGkr.Extraction.Rom
import MldsaGkr.Extraction.SetsFull.LiftBound

namespace MldsaGkr.Extraction.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.Protocol.Rom LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

theorem innerExtract_rom (D : ExactDecoder) (n : Count) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (Proof.Rom.Sets.familyVerifier p hp n.val n.depth)}[SetsBase.BreaksIn p hp D n z] ≤ SetsBase.epsRomIn p hp n Q := by
  rw [experiment_cache, prEvent_map]
  have h := Scheduled.innerExtract_logged2 p hp D n.val (Scheduled.legacy_tag p hp n) A Q hA
  rw [Scheduled.fixed_family p hp] at h
  simp only [Scheduled.fixed_good p n,
    Scheduled.fixed_extractor p hp (depth_ge n.val) (fixed_table_depth n.bounded)] at h
  exact h.trans (Scheduled.legacy_exact p hp n Q)

end MldsaGkr.Extraction.SetsFull
