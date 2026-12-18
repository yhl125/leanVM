import MldsaGkr.Extraction.Scheduled.Rom
import MldsaGkr.Extraction.Transfer

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem duplexVm_schedule (n : ℕ) (z : Digest × Proof) : DuplexVm (MldsaGkr.familyVerifier n (scheduleFor n) z) [] := by
  rw [duplexVm_iff_duplexP]
  exact (duplexP_innerSeed _ []).bind fun seed h' hs ↦ duplexP_runProof _ hs _

theorem romGameT_le_in (D : ExactDecoder) (n : ℕ)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advRG A) x) >>= fun a ↦
          (fun _ z ↦ postGT (MldsaGkr.familyVerifier n (scheduleFor n)) z) x a)}[BreaksInT D n a] ≤
      Pr{let z ← (simulateQ KeccakCalls.romImpl (romAdvG A)).run ∅ >>=
          romStepC (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksIn D n z] := by
  let V := MldsaGkr.familyVerifier n (scheduleFor n)
  set X := Common.advS2 Common.keccakPadding Common.KState.zero (advRG A)
  set J := (simulateQ HFS.romImpl X).run ∅ with hJ
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advRG A) x) >>= fun a ↦
        (fun _ z ↦ postGT V z) x a) =
      J >>= fun p ↦ (simulateQ HFS.romImpl (postGT V p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, hJ, X]
  rw [e1]
  have e2 : (simulateQ KeccakCalls.romImpl (romAdvG A)).run ∅ >>= romStepC V =ᵈ
      J >>= fun p ↦ romStepC V (p.1.1, cmap p.2) := by
    rw [romAdvG, simulateQ_map, StateT.run_map]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    rw [bind_map_left]
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  have ht := transcriptHashes_eq_of_mem_supportG A hp
  have hf := cacheF_fwdF0G A hp
  rw [postGT, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map,
    romStepC, prEvent_map]
  have h := (run'_toRHF (V p.1.1) p.2).prEvent_eq (fun v ↦ BreaksInT D n ((p.1.1, v), p.1.2))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  refine h.le.trans (prEvent_mono _ _ _ fun r hr ↦ ?_)
  refine ⟨hr.1, fun hg ↦ hr.2 ?_⟩
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun x ↦ cmap p.2 (.inl x) := by
    rw [ht]
    funext m
    rw [cmap_inl]
  have hc := Extraction.ExtractProofs.keysCover_hashesOf (keccakEvaluationsOfTranscript p.1.2)
  change GoodOut n p.1.1.1 (transcriptExtractIn D (depth n) p.1.1.1 p.1.2 p.1.1.2)
  unfold transcriptExtractIn
  rw [extractIn_keys_congr D _ _ hc
    (Extraction.ExtractProofs.keysCover_supportKeys (Extraction.ExtractProofs.finite_of_keysCover hc)),
    hH, show RpmVcv.fwdF0 p.1.2 = fun s ↦ cmap p.2 (.inr s) from funext fun s ↦ (hf s).symm]
  exact hg

theorem innerExtract_coins (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    {X : OracleComp (unifSpec + KeccakCalls) (Digest × Proof)} {Q : ℕ}
    (hX : Common.QueryCostAtMost X hashCalls Q) :
    Pr{let z ← (simulateQ KeccakCalls.romImpl X).run ∅ >>=
        romStepC (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksIn D n z] ≤ epsRomIn n Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (romStepC (MldsaGkr.familyVerifier n (scheduleFor n)))
    (BreaksIn D n) X Q hX ∅
  exact hle.trans (innerExtract_rom D n tag A Q hA)

theorem innerExtractRpm_det (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksInT D n z] ≤
      epsRomIn n Q + rpmError (Q + QV (generated (depth n)) * 4) := by
  have cost : ∀ z, Common.QueryCostAtMost (MldsaGkr.familyVerifier n (scheduleFor n) z) hashBlocks (QV (generated (depth n)) * 4) := by
    rw [scheduleFor, ite_eq_left tag.2]
    exact inner_permCost tag
  rw [(detRunT_evalDistEq A _).prEvent_eq, gameGT]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG A)
    (fun _ z ↦ postGT (MldsaGkr.familyVerifier n (scheduleFor n)) z)
    (fun _ z ↦ duplex_postGT _ (duplexVm_schedule _) z) (Q + QV (generated (depth n)) * 4)
    (isWeightBound_gameGT hA cost) (BreaksInT D n)
  exact h1.trans (add_le_add ((romGameT_le_in D n A).trans
    (innerExtract_coins D n tag (isWeightBound_romAdvG hA))) le_rfl)

theorem innerExtractRpm (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksInT D n z] ≤
      epsRomIn n Q + rpmError (Q + QV (generated (depth n)) * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (BreaksInT D n)
  exact hle.trans (innerExtractRpm_det D n tag A hA)

end MldsaGkr.Extraction.Scheduled
