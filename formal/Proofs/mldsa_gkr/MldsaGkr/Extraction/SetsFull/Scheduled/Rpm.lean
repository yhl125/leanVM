import MldsaGkr.Extraction.Scheduled.Rpm
import MldsaGkr.Extraction.SetsFull.Scheduled.Rom
import MldsaGkr.Extraction.SetsBase.Transfer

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

theorem duplexVm_schedule (n : ℕ) (z : Digest × Proof) : DuplexVm (Soundness.SetsRom.familyVerifier p hp n z) [] := by
  rw [duplexVm_iff_duplexP]
  exact (SetsBase.duplexP_innerSeed p hp _ []).bind fun seed h' hs ↦ duplexP_runProof _ hs _

theorem romGameT_le_in (D : ExactDecoder) (n : ℕ)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advRG A) x) >>= fun a ↦
          (fun _ z ↦ postGT (Soundness.SetsRom.familyVerifier p hp n) z) x a)}[SetsBase.Scheduled.BreaksInT p hp D n a] ≤
      Pr{let z ← (simulateQ KeccakCalls.romImpl (romAdvG A)).run ∅ >>=
          romStepC (Soundness.SetsRom.familyVerifier p hp n)}[SetsBase.Scheduled.BreaksIn p hp D n z] := by
  let V := Soundness.SetsRom.familyVerifier p hp n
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
      J >>= fun y ↦ romStepC V (y.1.1, cmap y.2) := by
    rw [romAdvG, simulateQ_map, StateT.run_map]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    rw [bind_map_left]
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun sample hs ↦ ?_
  have ht := transcriptHashes_eq_of_mem_supportG A hs
  have hf := cacheF_fwdF0G A hs
  rw [postGT, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map,
    romStepC, prEvent_map]
  have h := (run'_toRHF (V sample.1.1) sample.2).prEvent_eq (fun v ↦ SetsBase.Scheduled.BreaksInT p hp D n ((sample.1.1, v), sample.1.2))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  refine h.le.trans (prEvent_mono _ _ _ fun r hr ↦ ?_)
  refine ⟨hr.1, fun hg ↦ hr.2 ?_⟩
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript sample.1.2) =
      fun x ↦ cmap sample.2 (.inl x) := by
    rw [ht]
    funext m
    rw [cmap_inl]
  have hc := Extraction.ExtractProofs.keysCover_hashesOf (keccakEvaluationsOfTranscript sample.1.2)
  change SetsBase.Scheduled.GoodOut p n sample.1.1.1 (SetsBase.Scheduled.transcriptExtractIn p hp D (depth n) sample.1.1.1 sample.1.2 sample.1.1.2)
  delta SetsBase.Scheduled.transcriptExtractIn
  rw [SetsBase.Scheduled.extractIn_keys_congr p hp D _ _ hc
    (Extraction.ExtractProofs.keysCover_supportKeys (Extraction.ExtractProofs.finite_of_keysCover hc)),
    hH, show RpmVcv.fwdF0 sample.1.2 = fun s ↦ cmap sample.2 (.inr s) from funext fun s ↦ (hf s).symm]
  exact hg

theorem innerExtract_coins (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    {X : OracleComp (unifSpec + KeccakCalls) (Digest × Proof)} {Q : ℕ}
    (hX : Common.QueryCostAtMost X hashCalls Q) :
    Pr{let z ← (simulateQ KeccakCalls.romImpl X).run ∅ >>=
        romStepC (Soundness.SetsRom.familyVerifier p hp n)}[SetsBase.Scheduled.BreaksIn p hp D n z] ≤ SetsBase.Scheduled.epsRomIn p hp n Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (romStepC (Soundness.SetsRom.familyVerifier p hp n))
    (SetsBase.Scheduled.BreaksIn p hp D n) X Q hX ∅
  exact hle.trans (innerExtract_rom p hp D n tag A Q hA)

theorem innerExtractRpm_det (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (Soundness.SetsRom.familyVerifier p hp n)}[SetsBase.Scheduled.BreaksInT p hp D n z] ≤
      SetsBase.Scheduled.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp (depth n) * 4) := by
  have cost : ∀ z, Common.QueryCostAtMost (Soundness.SetsRom.familyVerifier p hp n z) hashBlocks (Soundness.SetsRom.QV p hp (depth n) * 4) := by
    exact SetsBase.Scheduled.inner_permCost p hp tag
  rw [(detRunT_evalDistEq A _).prEvent_eq, gameGT]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG A)
    (fun _ z ↦ postGT (Soundness.SetsRom.familyVerifier p hp n) z)
    (fun _ z ↦ duplex_postGT _ (duplexVm_schedule p hp _) z) (Q + Soundness.SetsRom.QV p hp (depth n) * 4)
    (isWeightBound_gameGT hA cost) (SetsBase.Scheduled.BreaksInT p hp D n)
  exact h1.trans (add_le_add ((romGameT_le_in p hp D n A).trans
    (innerExtract_coins p hp D n tag (isWeightBound_romAdvG hA))) le_rfl)

theorem innerExtractRpm (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (Soundness.SetsRom.familyVerifier p hp n)}[SetsBase.Scheduled.BreaksInT p hp D n z] ≤
      SetsBase.Scheduled.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp (depth n) * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (SetsBase.Scheduled.BreaksInT p hp D n)
  exact hle.trans (innerExtractRpm_det p hp D n tag A hA)

end MldsaGkr.Extraction.SetsFull.Scheduled
