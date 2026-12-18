import MldsaGkr.Extraction.Scheduled.Bound

namespace MldsaGkr.Extraction.Scheduled
open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Rom
open LeanVM.Protocol.Whir.Sound LeanVM.RpmVcv OracleComp OracleSpec
open MldsaGkr.Bridge.StatementTree (Record)
open scoped ENNReal

abbrev AdaptiveOutput := Σ i : Fin (2 ^ 24), (Fin (i.val + 1) → Record) × Proof

noncomputable def adaptiveV (a : AdaptiveOutput) : OracleComp KeccakCalls Bool :=
  let n := a.1.val + 1
  MldsaGkr.familyVerifier n (scheduleFor n) (dgOf n a.2.1, a.2.2)

noncomputable def adaptiveFailure (D : ExactDecoder)
    (A : OracleComp Common.RandomPermutationOracles AdaptiveOutput) : ℝ≥0∞ :=
  Pr{let z ← runAdversaryThen A adaptiveV}[
    z.1.2 = true ∧ ¬ PublicOut (z.1.1.1.val + 1) z.1.1.2.1
      (transcriptExtractIn D (depth (z.1.1.1.val + 1))
        (dgOf (z.1.1.1.val + 1) z.1.1.2.1) z.2 z.1.1.2.2)]

end MldsaGkr.Extraction.Scheduled
