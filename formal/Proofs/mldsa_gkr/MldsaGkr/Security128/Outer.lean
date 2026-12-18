/- Adapted from leanVM, Protocol/{LeanVMSoundAS,KnowledgeSoundness}.lean (MIT / Apache-2.0). -/
import MldsaGkr.Security128.Outer.Family
import MldsaGkr.Security128.Outer.Targets
import LeanVM.Protocol.LeanVMSoundAS
import LeanVM.Protocol.LeanVMRpm
import LeanVM.Protocol.Rpm.ExtractF
import LeanVM.Protocol.Rpm.RpmRelabel
import LeanVM.Protocol.Rpm.RomRelabel
import LeanVM.Protocol.ExperimentBridge

/-! Straight-line extraction for the original statement experiment at the sharpened
    rate. The transcript extractor uses the same codes as the certificate and lift. -/
namespace MldsaGkr.Security128.Outer

open LeanVM
set_option maxHeartbeats 2000000

section
open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom (cacheOf)
open scoped ENNReal

/-- **The agreement-set extractor of the random-oracle model**, over the exact tuple decoder `D`,
on the adversary's cached answers. -/
noncomputable def extractorAS (D : ExactDecoder) : Extractor := fun prog input answers π ↦
  extractAS D prog input (fun x ↦ answers (.inl x))
    (Extraction.supportKeys fun x ↦ answers (.inl x)) (fun t ↦ answers (.inr t)) π

/-- **The knowledge-soundness error for the agreement-set extractor**: the random-oracle theorem's,
a bad lifted round (`Sound.liftError`; with the seed unseen every round is lifted), and a fresh
hash answer of the verifier that is a root the replay reads (`rootCap · 2^-256` per call). -/
noncomputable def soundnessErrorAS (Q : ℕ) : ℝ≥0∞ :=
  ((Q + verifierQueries : ℕ) : ℝ≥0∞) * cap +
      (((Q + verifierQueries) * (Q + verifierQueries + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 +
    Sound.liftError +
    (verifierQueries : ℝ≥0∞) * (Sound.rootCap * (2 ^ 256 : ℝ≥0∞)⁻¹)

/-- **Knowledge soundness in the random-oracle model, for the agreement-set extractor.** For an
adversary making at most `Q` queries, which chooses the program, the public input and the proof,
the verifier accepts while `extractorAS D` does not return a valid execution of the program on
the public input with probability at most `soundnessErrorAS Q`. -/
theorem knowledgeSoundnessRomAS (D : ExactDecoder) {A : Adversary} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← experiment A}[Breaks (extractorAS D) z] ≤ soundnessErrorAS Q := by
  -- Read the certificate predicate at a boundary or the failure event from the final log.
  have h1 := romSound_logG Sound.anyProgram (anyCert openingIface strongOpening)
    Sound.leanVmSeeds (fun x ↦ Sound.rootOk_stmtHistory x) Sound.rowsFit_anyProgram cap
    (anyCert_bound openingIface strongOpening) A Q hA leanVmQueryBound
    Sound.isTotalQueryBound_leanVmFam
    (fun z ℓ ↦ Fail Sound.leanVmSeeds ℓ ∨
      Rom.verify (lookH ℓ) (lookF ℓ)
        (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2 ≠ some true ∨
      ¬ Sound.stmtG openingIface z.1.1 z.1.2 (extractedHistory (lookH ℓ) (lookF ℓ)
        (leanVmSeed (bytecodeWords z.1.1) (publicInputDigest z.1.2))
        (leanVmVerifierProgram (bytecodeWords z.1.1) (publicInputDigest z.1.2)) z.2))
    (fun z ℓ hf hv hb ↦ by
      simp only [Sound.leanVmSeeds, Sound.nodeAt_stmtHistory] at hv
      rcases hb with hb | hb | hb
      · exact absurd hb hf
      · exact absurd hv hb
      · exact ⟨doomed_of_doomedRun openingIface strongOpening hv
          (doomedRun_of_verify openingIface strongOpening z.1.1 z.1.2 hv),
          Sound.not_anyG_of (c := cacheOf ℓ) openingIface hv hb⟩)
  rw [Sound.logExperiment_eq_logged2, prEvent_map] at h1
  -- A bad lifted round and a fresh root.
  have h2 := prEvent_logged2_noBadOK_le A (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram)
    leanVmQueryBound Sound.isTotalQueryBound_leanVmFam D (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  have h3 := Sound.prEvent_logged2_roots_le A (Rom.verifierFam Sound.leanVmSeeds Sound.anyProgram)
    leanVmQueryBound Sound.isTotalQueryBound_leanVmFam (fun z ↦ bytecodeWords z.1.1)
    (fun z ↦ publicInputDigest z.1.2) (fun z ↦ z.2)
  rw [experiment_eq, expVerifier_eq, prEvent_map, soundnessErrorAS]
  refine (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add (h1.trans (le_of_eq ?_)) h2))
      (h3.trans (le_of_eq ?_))))
  · rintro w ⟨hacc, hno⟩
    dsimp only at hacc hno ⊢
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨⟨hn1, hn2, hn2'⟩, hn3, hn3'⟩ := hne
    have hf : ¬ Fail Sound.leanVmSeeds w.2.2 := fun h ↦ hn1 ⟨hacc, Or.inl h⟩
    have hv : Rom.verify (lookH w.2.2) (lookF w.2.2)
        (leanVmSeed (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
        (leanVmVerifierProgram (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
        w.1.1.2 = some true := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inl h)⟩
    have hG : Sound.stmtG openingIface w.1.1.1.1 w.1.1.1.2
        (extractedHistory (lookH w.2.2) (lookF w.2.2)
          (leanVmSeed (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
          (leanVmVerifierProgram (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2))
          w.1.1.2) := by
      by_contra h
      exact hn1 ⟨hacc, Or.inr (Or.inr h)⟩
    have hpre : w.1.2 <+: w.2.2 := not_not.mp hn2
    have hnb : NoBadOK D (bytecodeWords w.1.1.1.1) (publicInputDigest w.1.1.1.2) w.1.1.2
        w.1.2 w.2.2 := by
      by_contra h
      exact hn2' ⟨hf, h⟩
    obtain ⟨t, ht, htv⟩ := extractAS_valid D hf hpre hv hG hnb hn3'
      (Extraction.ExtractProofs.keysCover_supportKeys
        (Extraction.ExtractProofs.finite_of_keysCover (Sound.keysCover_lookH w.1.2)))
    exact hno ⟨t, ht, htv⟩
  · rw [leanVmQueryBound_eq, failBound_of_offs_nil rfl]
    rfl
  · rw [leanVmQueryBound_eq]
    rfl

end

open LeanVM.RpmVcv
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open OracleComp OracleSpec
open scoped ENNReal

/-- **The agreement-set extractor on a transcript of permutation queries**: on its Keccak-256
evaluations and its `F` answers. -/
noncomputable def transcriptExtractorASWithHash (D : ExactDecoder) (prog : LeanIsaProgram)
    (input : PublicInput) (T : PermutationTranscript) (proof : Proof) : Option (Execution prog) :=
  extractAS D prog input (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (RpmVcv.fwdF0 T) proof

/-- **The agreement-set extractor in the random-permutation model**, on the adversary's
transcript, its coins left out. -/
noncomputable def transcriptExtractorAS (D : ExactDecoder) : StraightLineExtractorVcv :=
  fun prog input T proof ↦
    transcriptExtractorASWithHash D prog input (permutationQueriesVcv T) proof

/-- The adversary breaks soundness for the agreement-set extractor, in the experiment with the two
calls. -/
def BreaksASWithHash (D : ExactDecoder) (z : ExperimentOutcomeWithHash) : Prop :=
  z.accepted ∧ ¬ ∃ t, transcriptExtractorASWithHash D z.program z.input z.transcript z.proof = some t ∧
    ValidExecution z.program z.input t

/-- Coins do not help against the agreement-set extractor in the random-oracle model. -/
theorem knowledgeSoundnessAS_coins (D : ExactDecoder)
    {B : OracleComp (unifSpec + KeccakCalls) (ProgramAndInput × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B hashCalls Q) :
    Pr{let z ← experimentCoins B}[Breaks (extractorAS D) z] ≤ soundnessErrorAS Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (fun p ↦ do
      let (verdict, cache) ←
        (simulateQ KeccakCalls.randomOracle (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1 p.1.1.2 p.1.2)).run p.2
      return ((p.1, verdict), cache, p.2)) (Breaks (extractorAS D)) B Q hB ∅
  exact hle.trans (knowledgeSoundnessRomAS D hA)

/-- **The random-oracle game of the transfer is bounded by the random-oracle experiment** of the
transfer's adversary, for the agreement-set extractor: the transcript's evaluations are the
cache's hash answers and its `F` answers the cache's, so the two extractors return the same. -/
theorem romGame_leAS (D : ExactDecoder) (A : DetAdversary) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
          (fun _ z ↦ postR z) x a)}[BreaksASWithHash D a] ≤
      Pr{let z ← experimentCoins (romAdv A)}[Breaks (extractorAS D) z] := by
  set X := Common.advS2 Common.keccakPadding Common.KState.zero (advR A)
  set J := (simulateQ HFS.romImpl X).run ∅ with hJ
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
        (fun _ z ↦ postR z) x a) =
      J >>= fun p ↦ (simulateQ HFS.romImpl (postR p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, hJ, X]
  rw [e1]
  have e2 : experimentCoins (romAdv A) =ᵈ J >>= fun p ↦ verifierPhase p.1.1 (cmap p.2) := by
    rw [experimentCoins_eq, romAdv, simulateQ_map, StateT.run_map]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    rw [bind_map_left]
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  have ht := transcriptHashes_eq_of_mem_support A hp
  have hf := cacheF_fwdF0 A hp
  rw [postR, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map,
    verifierPhase, prEvent_map]
  have h := (run'_toRHF (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1.1 p.1.1.1.2
    p.1.1.2) p.2).prEvent_eq (fun v ↦ BreaksASWithHash D ((p.1.1, v), p.1.2))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  refine h.le.trans (prEvent_mono _ _ _ fun r hr ↦ ?_)
  refine ⟨hr.1, fun ⟨t, hte, htv⟩ ↦ hr.2 ⟨t, ?_, htv⟩⟩
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun x ↦ cmap p.2 (.inl x) := by
    rw [ht]
    funext m
    rw [cmap_inl]
  unfold transcriptExtractorASWithHash
  have hc : Extraction.MerkleProofs.KeysCover (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2))
      ((keccakEvaluationsOfTranscript p.1.2).map (·.1)) :=
    Extraction.ExtractProofs.keysCover_hashesOf _
  rw [extractAS_keys_congr D _ _ hc
    (Extraction.ExtractProofs.keysCover_supportKeys (Extraction.ExtractProofs.finite_of_keysCover hc)),
    hH, show RpmVcv.fwdF0 p.1.2 = fun s ↦ cmap p.2 (.inr s) from funext fun s ↦ (hf s).symm]
  exact hte

/-- **Knowledge soundness in the random-permutation model, for the agreement-set extractor**, for
a deterministic adversary of at most `Q` queries to `π` and `π⁻¹`. -/
theorem knowledgeSoundnessRpmAS (D : ExactDecoder) {A : DetAdversary} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detExperiment A}[BreaksASWithHash D z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  rw [(detExperiment_evalDistEq A).prEvent_eq, game]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advR A) (fun _ z ↦ postR z)
    (fun _ z ↦ duplex_postR z) (Q + verifierPermCalls) (isWeightBound_game hA)
    (BreaksASWithHash D)
  refine h1.trans (add_le_add ((romGame_leAS D A).trans ?_) le_rfl)
  exact knowledgeSoundnessAS_coins D (isWeightBound_romAdv hA)

/-- The same, for an adversary with coins. -/
theorem knowledgeSoundnessRpmAS_coins (D : ExactDecoder) {B : RandomPermutationAdversaryVcv} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← soundnessExperimentWithHash B}[BreaksASWithHash D z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  obtain ⟨A, hA, hle⟩ := rpmExperiment_le_det hB (BreaksASWithHash D)
  exact hle.trans (knowledgeSoundnessRpmAS D hA)

/-- Both directions of the permutation are charged, on every path, coins free. -/
theorem outer_rpm (D : ExactDecoder) {B : RandomPermutationAdversaryVcv} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← knowledgeSoundnessExperimentVcv B}[
        BreaksKnowledgeSoundnessVcv (transcriptExtractorAS D) z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  have h := knowledgeSoundnessRpmAS_coins D hB
  rw [← map_soundnessExperiment, prEvent_map] at h
  exact h

end MldsaGkr.Security128.Outer
