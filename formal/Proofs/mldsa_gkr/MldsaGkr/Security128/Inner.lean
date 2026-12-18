import MldsaGkr.Security128.Ledger

/-! Specialize Soundness/Rom and Extraction/Scheduled before their final rounding.
    The seed offset list is empty. All three logs retain the exact N(N+1) term. -/
namespace MldsaGkr.Security128

open scoped ENNReal
open MldsaGkr.Extraction.Scheduled
open MldsaGkr.Extraction (romStepC experiment_cache detRunT rpmRunT_le_det postGT gameGT
  detRunT_evalDistEq duplex_postGT isWeightBound_gameGT)
set_option maxHeartbeats 4000000

noncomputable def logFee (N : ℕ) (e : ℝ≥0∞) : ℝ≥0∞ :=
  (N : ℝ≥0∞) * e + ((N * (N+1) : ℕ) : ℝ≥0∞) / 2^255

noncomputable def price (c : ℕ) : ℝ≥0∞ := (c : ℝ≥0∞) * 2⁻¹ ^ 192

theorem paid {p} (lo : 4 ≤ p) (hi : p ≤ 24) :
    let s := generated p
    ε s s.ℓ₀ ≤ price (subtotal p) := by
  have h := audited lo hi
  simp only [audit, Bool.and_eq_true, List.all_eq_true, rowOK, decide_eq_true_eq] at h
  refine iSup_le fun r => iSup_le fun hr => ?_
  obtain ⟨a,b⟩ := h.2 r hr
  rw [LeanVM.Protocol.Whir.Params.div_card]
  refine le_trans (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr a) _) _) ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, mul_comm _ ((charge _ _ : ℝ≥0∞) * _),
    mul_assoc (charge _ _ : ℝ≥0∞), ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, mul_one]
  exact mul_le_mul_left (Nat.cast_le.mpr b) _

section
open MldsaGkr.Proof MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom OracleComp OracleSpec
theorem priced_rom_of_certificate (n : Nat) (s : Schedule (depth n)) (hs : Checked (depth n) s)
    (G : Verifier.Digest → List Ev → Prop) (C : ∀ d, CertG (program n s d) (G d))
    (init : ∀ d, (C d).D []) (e : ℝ≥0∞)
    (bound : ∀ d h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (C d).ε h ≤ e)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    PrFullLog A (familyVerifier n s) (acceptAndBadAt n s G) ≤
      logFee (QA + QV s) e := by
  let P := program n s
  let seeds := MldsaGkr.Proof.Rom.innerSeeds n (depth n)
  have family : verifierFam seeds (guardedFamily P) = familyVerifier n s := by
    funext z
    simp only [verifierFam,seeds,MldsaGkr.Proof.Rom.innerSeeds,family_node]
    rfl
  unfold PrFullLog acceptAndBadAt
  rw [←family]
  rw [logFee, ← failBound_of_offs_nil (σ := seeds) rfl]
  refine romSound_logG (guardedFamily P) (familyCert C) seeds (family_root P) (by
      rw [show P = MldsaGkr.Verifier.program n s from program_eq_verifier n s]
      exact MldsaGkr.Verifier.digestProgram_rowsFit n s) e
    (family_discount C bound) A QA hA _ (fun z => family ▸ queryBound n s hs z)
    (fun z l => Fail seeds l ∨ Compile.Rom.verify (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1)
      (P z.1) z.2 ≠ some true ∨ ¬ G z.1 (replayHistory n s z l)) ?_
  intro z l hf hv bad
  change Compile.Rom.verify _ _ (MldsaGkr.Proof.Rom.innerSeed z.1) (nodeAt _ (innerRoot z.1)) _ = _ at hv
  rw [family_node] at hv
  rcases bad with fail | reject | wrong
  · exact (hf fail).elim
  · exact (reject hv).elim
  constructor
  · refine ⟨innerRoot z.1, ?_, le_rfl, (family_root P z.1).2.1, ?_⟩
    · change innerRoot z.1 <+: extractedFrom (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1)
        (nodeAt _ (innerRoot z.1)) (innerRoot z.1) z.2
      rw [family_node,extractedFrom_eq _ _ _ _ _ _ hv]
      exact List.prefix_append ..
    · change anyD C (innerRoot z.1)
      simpa only [List.append_nil] using (anyD_iff C z.1 []).mpr (init _)
  · rintro ⟨d,h,he,ok⟩
    change extractedFrom (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1)
      (nodeAt _ (innerRoot z.1)) (innerRoot z.1) _ = innerRoot d ++ h at he
    rw [family_node,extractedFrom_eq _ _ _ _ _ _ hv] at he
    have de := innerRoot_eq_of_prefix ⟨_,he.symm⟩ (List.prefix_append _ _)
    subst d
    apply wrong
    change G _ (extractedHistory (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1) (P z.1) z.2)
    rwa [List.append_cancel_left he]

theorem full_log {n : ℕ} (tag : validCount n)
    (A : OracleComp KeccakCalls (Digest256 × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    let s := generated (depth n)
    ∀ G ∈ [TraceGood n s, GoodCand n s],
      PrFullLog A (familyVerifier n s) (acceptAndBadAt n s G) ≤
        logFee (Q + QV s) (price (subtotal (depth n))) := by
  let s := generated (depth n)
  have hh := header_of_tag (n := n) tag.2
  have hs : Checked (depth n) s := (profile n tag.1 tag.2).property
  have fee := paid (depth_ge n) (by have := tag.2; omega)
  have bound := fun d h => (group_discount n tag.1 hh s hs d h).trans fee
  dsimp only
  intro G mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact priced_rom_of_certificate n s hs _ (cert n s) (fun _ => cert_start hh hs) _ bound A Q hA
  · exact priced_rom_of_certificate n s hs _ (candidateCert hs) (fun _ => cert_start hh hs) _ bound A Q hA
end

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

noncomputable def innerRom (n Q : ℕ) : ℝ≥0∞ :=
  let p := depth n
  let v := QV (generated p)
  logFee (Q + v) (price (subtotal p)) + WhirExt.liftErrorS (generated p) +
    (v : ℝ≥0∞) * (rootCount p * (2^256 : ℝ≥0∞)⁻¹)

theorem priced_inner_partI_logged2 {n : ℕ} (tag : validCount n)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ)
    (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (MldsaGkr.familyVerifier n (generated (depth n)))}[
      acceptAndBadAt n (generated (depth n)) (TraceGood n (generated (depth n)))
      ((w.1.1, w.2.1), w.2.2)] ≤
      logFee (Q + QV (generated (depth n))) (price (subtotal (depth n))) := by
  have full := full_log tag A Q hA _ List.mem_cons_self
  rw [PrFullLog, logExperiment_eq_logged2, prEvent_map] at full
  exact full

theorem priced_innerExtract_logged2 (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (MldsaGkr.familyVerifier n (scheduleFor n))}[w.2.1 = true ∧
      ¬ GoodOut n w.1.1.1 (extractIn D (depth n) w.1.1.1 (lookH w.1.2)
        (Extraction.supportKeys (lookH w.1.2)) (lookF w.1.2) w.1.1.2)] ≤ innerRom n Q := by
  rw [scheduleFor, ite_eq_left tag.2]
  let V := MldsaGkr.familyVerifier n (generated (depth n))
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; lia
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  have hV := queryBound n _ hs
  have h₁ := priced_inner_partI_logged2 tag A Q hA
  have h₂ := prEvent_logged2_noBadOKI_le A V _ hV D n lo hi hs Prod.fst Prod.snd
  have h₃ := prEvent_logged2_rootsI_le A V _ hV (depth n) Prod.fst Prod.snd
  apply (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add h₁ h₂)) h₃))
  rintro w ⟨accepted, bad⟩
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨⟨hfull, hprefix, noLift⟩, _, roots⟩ := hn
  have good := not_or.mp (fun h ↦ hfull ⟨accepted, h⟩)
  have hf := good.1
  have replay := not_ne_iff.mp (not_or.mp good.2).1
  have run := not_not.mp (not_or.mp good.2).2
  have nb := Classical.byContradiction fun h ↦ noLift ⟨hf,h⟩
  exact bad (extractIn_valid D tag hf (not_not.mp hprefix) replay run nb roots
    (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover (keysCover_lookH _))))

theorem priced_innerExtract_rom (D : ExactDecoder) (n : ℕ) (tag : validCount n) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksIn D n z] ≤ innerRom n Q := by
  rw [experiment_cache, prEvent_map]
  exact priced_innerExtract_logged2 D n tag A Q hA

open LeanVM.RpmVcv
open MldsaGkr.Bridge.StatementTree (Record)

theorem priced_innerExtract_coins (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    {X : OracleComp (unifSpec + KeccakCalls) (Digest × Proof)} {Q : ℕ}
    (hX : Common.QueryCostAtMost X hashCalls Q) :
    Pr{let z ← (simulateQ KeccakCalls.romImpl X).run ∅ >>=
        romStepC (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksIn D n z] ≤ innerRom n Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (romStepC (MldsaGkr.familyVerifier n (scheduleFor n)))
    (BreaksIn D n) X Q hX ∅
  exact hle.trans (priced_innerExtract_rom D n tag A Q hA)

theorem priced_innerExtractRpm_det (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksInT D n z] ≤
      innerRom n Q + rpmError (Q + QV (generated (depth n)) * 4) := by
  have cost : ∀ z, Common.QueryCostAtMost (MldsaGkr.familyVerifier n (scheduleFor n) z) hashBlocks (QV (generated (depth n)) * 4) := by
    rw [scheduleFor, ite_eq_left tag.2]
    exact inner_permCost tag
  rw [(detRunT_evalDistEq A _).prEvent_eq, gameGT]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG A)
    (fun _ z ↦ postGT (MldsaGkr.familyVerifier n (scheduleFor n)) z)
    (fun _ z ↦ duplex_postGT _ (duplexVm_schedule _) z) (Q + QV (generated (depth n)) * 4)
    (isWeightBound_gameGT hA cost) (BreaksInT D n)
  exact h1.trans (add_le_add ((romGameT_le_in D n A).trans
    (priced_innerExtract_coins D n tag (isWeightBound_romAdvG hA))) le_rfl)

theorem priced_innerExtractRpm (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (MldsaGkr.familyVerifier n (scheduleFor n))}[BreaksInT D n z] ≤
      innerRom n Q + rpmError (Q + QV (generated (depth n)) * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (BreaksInT D n)
  exact hle.trans (priced_innerExtractRpm_det D n tag A hA)

theorem priced_innerExtractRpm_public (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        MldsaGkr.familyVerifier n (scheduleFor n) (dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ PublicOut n z.1.1.1
        (transcriptExtractIn D (depth n) (dgOf n z.1.1.1) z.2 z.1.1.2)] ≤
      innerRom n Q + rpmError (Q + QV (generated (depth n)) * 4) := by
  let f : ((Fin n → Record) × Proof) → Digest × Proof := fun a ↦ (dgOf n a.1, a.2)
  have h := priced_innerExtractRpm D n tag (B := f <$> B) (Common.isWeightBound_map f hB)
  rw [runAdversaryThen_map, prEvent_map] at h
  exact (prEvent_mono _ _ _ fun z ⟨accepted, bad⟩ ↦
    ⟨accepted, fun good ↦ bad (public_or_collision_of_goodOut tag z.1.1.1 good)⟩).trans h

end MldsaGkr.Security128
