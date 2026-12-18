import MldsaGkr.Security128.Combined

namespace MldsaGkr.Security128

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Rom LeanVM.Guest.Batch OracleComp OracleSpec
open MldsaGkr.Extraction.Scheduled MldsaGkr.Verifier
open scoped ENNReal
set_option maxHeartbeats 2000000

/-- The three classical random-oracle events before any permutation transfer. -/
theorem pure_rom {n X : ℕ} (tag : validCount n)
    {image : List K} (pad : image.length = 2 ^ Nat.log2 image.length)
    (dim : Nat.log2 image.length ≤ 34) (Do Di : ExactDecoder)
    (A : Adversary) (B : OracleComp KeccakCalls (Digest × Proof))
    (C : OracleComp KeccakCalls (Unit × Proof))
    (hA : A.IsTotalQueryBound X) (hB : B.IsTotalQueryBound X) (hC : C.IsTotalQueryBound X) :
    min 1 (Pr{let z ← experiment A}[Breaks (Outer.extractorAS Do) z] +
      Pr{let z ← (simulateQ KeccakCalls.randomOracle B).run ∅ >>=
        Extraction.romStepC (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksIn Di n z] +
      Pr{let z ← romExperiment C (verifierFam batchSeeds (boundedBatchingProgram 17 image))}[
        z.1.2 = true ∧ StreamChildClaimFalse image 17 z.1.1.2]) ≤ bound n X := by
  rw [bound, ite_eq_left tag]
  rcases le_or_gt X (2^128) with cap | large
  · have lo := depth_ge n
    have hi : depth n ≤ 24 := by have := tag.2; omega
    have batch := batch_rom pad (show 17 ≤ 2^64 - 1 by decide) C X hC
    rw [failBound_batchSeeds] at batch
    rw [← three_fees]
    exact min_le_min le_rfl (add_le_add (add_le_add
      ((Outer.knowledgeSoundnessRomAS Do hA).trans (le_self_add.trans (outer_fee lo hi cap)))
      ((priced_innerExtract_rom Di n tag B X hB).trans (le_self_add.trans (inner_fee tag cap))))
      (batch.trans (le_self_add.trans (splice_fee lo hi dim cap))))
  · rw [min_eq_left (large_log _ large)]
    exact min_le_left ..

end MldsaGkr.Security128
