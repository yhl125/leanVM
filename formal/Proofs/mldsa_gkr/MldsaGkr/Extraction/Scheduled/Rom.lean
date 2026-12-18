import MldsaGkr.Extraction.Rom
import MldsaGkr.Extraction.Scheduled.Cost

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

theorem innerExtract_rom (D : ExactDecoder) (n : ℕ) (tag : validCount n) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksIn D n z] ≤ epsRomIn n Q := by
  rw [experiment_cache, prEvent_map]
  exact innerExtract_logged2 D n tag A Q hA

end MldsaGkr.Extraction.Scheduled
