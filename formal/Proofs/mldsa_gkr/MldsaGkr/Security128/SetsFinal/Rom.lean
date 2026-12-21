import MldsaGkr.Security128.SetsFinal.Combined

namespace MldsaGkr.Security128.SetsFinal

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Contraction.Sets
open MldsaGkr.Verifier (Digest)
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Rom LeanVM.Guest.Batch OracleComp OracleSpec
open scoped ENNReal
set_option maxHeartbeats 2000000

/-- The three classical random-oracle events with a digest as the inner statement.
Only the inner verifier rejects off its domain. -/
theorem pure_rom (p : Params) (hp : Wide p) {n X : ℕ} (tag : Verifier.Sets.validCount (variant p hp) n)
    {im : Image} (image : CommonImage im) (Do Di : ExactDecoder)
    (A : Adversary) (B : OracleComp KeccakCalls (Digest × Proof))
    (C : OracleComp KeccakCalls (Unit × Proof))
    (hA : A.IsTotalQueryBound X) (hB : B.IsTotalQueryBound X) (hC : C.IsTotalQueryBound X) :
    min 1 (Pr{let z ← experiment A}[(∃ a, Sets.CommonStatement im a z.program z.input) ∧
        Breaks (Outer.extractorAS Do) z] +
      Pr{let z ← (simulateQ KeccakCalls.randomOracle B).run ∅ >>=
        Extraction.romStepC (Soundness.SetsRom.familyVerifier p hp n)}[
          Extraction.SetsBase.Scheduled.BreaksIn p hp Di n z] +
      Pr{let z ← romExperiment C (verifierFam batchSeeds (boundedBatchingProgram 17 im.bytecode))}[
        z.1.2 = true ∧ StreamChildClaimFalse im.bytecode 17 z.1.1.2]) ≤ bound p hp n X := by
  rw [bound, ite_eq_left tag]
  rcases le_or_gt X (2^128) with cap | large
  · have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
    rw [← SetsInner.three_fees]
    exact min_le_min le_rfl (add_le_add (add_le_add
      ((Sets.Outer.outer_rom im Do hA).trans (le_self_add.trans (SetsInner.outer_fee p hp ok cap)))
      ((SetsInner.priced_innerExtract_rom p hp Di n tag B X hB).trans
        (le_self_add.trans (SetsInner.inner_fee p hp tag cap))))
      ((Sets.splice_rom image hC).trans (le_self_add.trans (SetsInner.splice_fee p hp ok image cap))))
  · rw [min_eq_left (SetsInner.large_log p hp _ large)]
    exact min_le_left ..

end MldsaGkr.Security128.SetsFinal
