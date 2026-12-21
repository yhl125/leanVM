import MldsaGkr.Extraction.Scheduled.Rom
import MldsaGkr.Extraction.SetsFull.Rom
import MldsaGkr.Extraction.SetsBase.Scheduled.Cost

namespace MldsaGkr.Extraction.SetsFull.Scheduled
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

theorem innerExtract_rom (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (Soundness.SetsRom.familyVerifier p hp n)}[SetsBase.Scheduled.BreaksIn p hp D n z] ≤ SetsBase.Scheduled.epsRomIn p hp n Q := by
  rw [experiment_cache, prEvent_map]
  exact innerExtract_logged2 p hp D n tag A Q hA

end MldsaGkr.Extraction.SetsFull.Scheduled
