import MldsaGkr.Extraction.Scheduled.AdaptiveRpm.Cut

namespace MldsaGkr.Extraction.Scheduled
open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Rom
open LeanVM.Protocol.Whir.Sound LeanVM.RpmVcv OracleComp OracleSpec
open MldsaGkr.Bridge.StatementTree (Record)
open scoped ENNReal

namespace Adaptive
open LeanVM.Semantics LeanVM.Protocol.KeccakHash

private def cacheBad (D : ExactDecoder)
    (z : (Output × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) :=
  BreaksIn D (count z.1.1.1) ((z.1.1.2, z.1.2), z.2)

private def transcriptBad (D : ExactDecoder) (z : (Output × Bool) × PermutationTranscript) :=
  BreaksInT D (count z.1.1.1) ((z.1.1.2, z.1.2), z.2)

/-- Freeze private draws for the cache event only, retaining the prover's cache at the cut. -/
private theorem coins (D : ExactDecoder) {X : OracleComp (unifSpec + KeccakCalls) Output}
    {Q : ℕ} (hX : Common.QueryCostAtMost X hashCalls Q) :
    Pr{let z ← (simulateQ KeccakCalls.romImpl X).run ∅ >>= romStepC verifier}[cacheBad D z] ≤
      errorWithLift Q 24 (2⁻¹ ^ 173) := by
  obtain ⟨A, hA, hle⟩ := exists_det (romStepC verifier) (cacheBad D) X Q hX ∅
  apply hle.trans
  rw [experiment_cache, prEvent_map]
  exact logged_bound D A hA

/-- The two simulated caches agree with the transcript at the chosen count. -/
private theorem simulation (D : ExactDecoder)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) Output) :
    Pr{let z ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun _ ↦
        Common.advS2 Common.keccakPadding Common.KState.zero (advRG A) >>= postGT verifier)}[
      transcriptBad D z] ≤
    Pr{let z ← (simulateQ KeccakCalls.romImpl (romAdvG A)).run ∅ >>= romStepC verifier}[
      cacheBad D z] := by
  let X := Common.advS2 Common.keccakPadding Common.KState.zero (advRG A)
  let J := (simulateQ HFS.romImpl X).run ∅
  have e : (simulateQ KeccakCalls.romImpl (romAdvG A)).run ∅ >>= romStepC verifier =ᵈ
      J >>= fun p ↦ romStepC verifier (p.1.1, cmap p.2) := by
    rw [romAdvG, simulateQ_map, StateT.run_map, bind_map_left]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  have run : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun _ ↦
      X >>= postGT verifier) =
      J >>= fun p ↦ (simulateQ HFS.romImpl (postGT verifier p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, J]
  rw [e.prEvent_eq, run]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  have ht := transcriptHashes_eq_of_mem_supportG A hp
  have hf := cacheF_fwdF0G A hp
  rw [postGT, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map,
    romStepC, prEvent_map]
  have h := (run'_toRHF (verifier p.1.1) p.2).prEvent_eq
    (fun v ↦ transcriptBad D ((p.1.1, v), p.1.2))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  refine h.le.trans (prEvent_mono _ _ _ fun r hr ↦ ⟨hr.1, fun hg ↦ hr.2 ?_⟩)
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun x ↦ cmap p.2 (.inl x) := by
    rw [ht]
    funext m
    rw [cmap_inl]
  have hc := Extraction.ExtractProofs.keysCover_hashesOf (keccakEvaluationsOfTranscript p.1.2)
  change GoodOut (count p.1.1.1) (digest p.1.1)
    (transcriptExtractIn D (level p.1.1) (digest p.1.1) p.1.2 (proof p.1.1))
  unfold transcriptExtractIn
  rw [extractIn_keys_congr D _ _ hc
    (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover hc)),
    hH, show RpmVcv.fwdF0 p.1.2 = fun s ↦ cmap p.2 (.inr s) from funext fun s ↦ (hf s).symm]
  exact hg

private theorem transfer (D : ExactDecoder)
    {B : OracleComp Common.RandomPermutationOracles Output} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B verifier}[transcriptBad D z] ≤
      errorWithLift Q 24 (2⁻¹ ^ 173) + rpmError (Q + QV (generated 24) * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB verifier (transcriptBad D)
  apply hle.trans
  have blocks (a : Output) :
      Common.QueryCostAtMost (verifier a) hashBlocks (QV (generated 24) * 4) := by
    rw [verifier, schedule]
    exact (inner_permCost (valid a.1) a.2).mono
      (Nat.mul_le_mul_right _ (maxima (depth_ge _) (cap a.1)).1)
  rw [(detRunT_evalDistEq A _).prEvent_eq, gameGT]
  obtain ⟨h, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG A)
    (fun _ ↦ postGT verifier)
    (fun _ ↦ duplex_postGT verifier (fun a ↦ duplexVm_schedule (count a.1) a.2))
    (Q + QV (generated 24) * 4) (isWeightBound_gameGT hA blocks) (transcriptBad D)
  exact h.trans (add_le_add ((simulation D A).trans (coins D (isWeightBound_romAdvG hA))) le_rfl)

end Adaptive

/-- One permutation transfer for the joint failure event on the original ordered records. -/
theorem innerExtractRpm_adaptive (D : ExactDecoder)
    {A : OracleComp Common.RandomPermutationOracles AdaptiveOutput}
    {Q : ℕ} (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    adaptiveFailure D A ≤
      errorWithLift Q 24 (2⁻¹ ^ 173) + rpmError (Q + QV (generated 24) * 4) := by
  let f (a : AdaptiveOutput) : Adaptive.Output :=
    (a.1, dgOf (a.1.val + 1) a.2.1, a.2.2)
  have h := Adaptive.transfer D (Common.isWeightBound_map f hA)
  rw [runAdversaryThen_map, prEvent_map] at h
  exact (prEvent_mono _ _ _ (fun z ⟨accepted, bad⟩ ↦
    ⟨accepted, fun good ↦ bad
      (public_or_collision_of_goodOut (Adaptive.valid z.1.1.1) z.1.1.2.1 good)⟩)).trans h

/-- The public simplification at the maximum depth, including budgets above 2^128. -/
theorem innerExtractRpm_adaptive_simple (D : ExactDecoder)
    {A : OracleComp Common.RandomPermutationOracles AdaptiveOutput}
    {Q : ℕ} (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    adaptiveFailure D A ≤
      ((Q + 2 ^ 26 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 128 +
        5 * ((Q + 2 ^ 26 : ℕ) : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  rcases le_or_gt Q (2 ^ 128) with h | h
  · have simple := simple_with_lift (2 ^ 24) ((sizeGuard_iff _).mpr ⟨by decide, le_rfl⟩) h _ le_rfl
    rw [Adaptive.depth_top] at simple
    exact (innerExtractRpm_adaptive D hA).trans simple
  · have simple := one_le_innerSimple (2 ^ 24) h
    rw [Adaptive.depth_top] at simple
    exact (prEvent_le_one _).trans simple

end MldsaGkr.Extraction.Scheduled
