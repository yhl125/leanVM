import MldsaGkr.Security128.SetsInner.Ledger
import MldsaGkr.Security128.Inner

/-! Price the scheduled experiments before rounding the full-log loss.
The empty seed offset list gives exactly N(N+1) in the second term. -/
namespace MldsaGkr.Security128.SetsInner

open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Soundness
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)
set_option maxHeartbeats 4000000

theorem paid {n} (tag : Verifier.Sets.validCount (variant p hp) n) :
    SetsRom.ε p hp n ≤ price (subtotal p hp (depth n)) := by
  rw [SetsRom.error_eq p hp tag]
  have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
  refine iSup_le fun r => iSup_le fun hr => ?_
  obtain ⟨_,a,b⟩ := Profiles.all_prices _ ok.1 (depth_le ok) hr
  rw [LeanVM.Protocol.Whir.Params.div_card]
  refine le_trans (mul_le_mul_right (mul_le_mul_left (Nat.cast_le.mpr a) _) _) ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, mul_comm _ ((charge _ _ : ℝ≥0∞) * _),
    mul_assoc (charge _ _ : ℝ≥0∞), ← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_pow, mul_one]
  exact mul_le_mul_left (Nat.cast_le.mpr b) _

section
open MldsaGkr.Verifier (innerRoot innerRoot_eq_of_prefix guardedFamily)
open MldsaGkr.Proof.Rom.Sets (innerSeeds innerSeed)

theorem priced_rom_of_certificate {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n)
    (G : Verifier.Digest → List Ev → Prop) (C : ∀ x, CertG (SetsRom.program p hp n x) (G x))
    (init : ∀ x, (C x).D []) (e : ℝ≥0∞)
    (bound : ∀ x h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (C x).ε h ≤ e)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    SetsRom.PrFullLog A (SetsRom.familyVerifier p hp n) (SetsRom.acceptAndBadAt p hp n G) ≤
      logFee (QA + SetsRom.QV p hp (depth n)) e := by
  let P := SetsRom.program p hp n
  let seeds := innerSeeds p hp n (depth n)
  have family : verifierFam seeds (guardedFamily P) = SetsRom.familyVerifier p hp n := by
    rw [← SetsRom.digest_family p hp ok]
    exact SetsRom.verifierFam_program p hp ok
  delta SetsRom.PrFullLog MldsaGkr.PrFullLog SetsRom.acceptAndBadAt
  rw [←family]
  delta logFee
  rw [← failBound_of_offs_nil (σ := seeds) rfl]
  refine romSound_logG (guardedFamily P) (SetsRom.familyCert p hp C) seeds (SetsRom.family_root p hp n)
    (SetsRom.family_rows p hp ok) e (SetsRom.family_discount p hp C bound) A QA hA _
    (fun z => family ▸ SetsRom.queryBound p hp ok z)
    (fun z l => Fail seeds l ∨ SetsRom.replay p hp n z l ≠ some true ∨ ¬ G z.1 (SetsRom.history p hp n z l)) ?_
  intro z l hf hv bad
  change Compile.Rom.verify _ _ (innerSeed p hp z.1) (nodeAt _ (innerRoot z.1)) _ = _ at hv
  rw [MldsaGkr.family_node] at hv
  rcases bad with fail | reject | wrong
  · exact (hf fail).elim
  · exact (reject hv).elim
  constructor
  · refine ⟨innerRoot z.1, ?_, le_rfl, (SetsRom.family_root p hp n z.1).2.1, ?_⟩
    · change innerRoot z.1 <+: extractedFrom (lookH l) (lookF l) (innerSeed p hp z.1)
        (nodeAt _ (innerRoot z.1)) (innerRoot z.1) z.2
      rw [MldsaGkr.family_node,extractedFrom_eq _ _ _ _ _ _ hv]
      exact List.prefix_append ..
    · change anyD C (innerRoot z.1)
      simpa only [List.append_nil] using (SetsRom.anyD_iff p hp C z.1 []).mpr (init _)
  · rintro ⟨x,h,he,good⟩
    change extractedFrom (lookH l) (lookF l) (innerSeed p hp z.1)
      (nodeAt _ (innerRoot z.1)) (innerRoot z.1) _ = innerRoot x ++ h at he
    rw [MldsaGkr.family_node,extractedFrom_eq _ _ _ _ _ _ hv] at he
    have de := innerRoot_eq_of_prefix ⟨_,he.symm⟩ (List.prefix_append _ _)
    subst x
    apply wrong
    change G _ (extractedHistory (lookH l) (lookF l) (innerSeed p hp z.1) (P z.1) z.2)
    rwa [List.append_cancel_left he]

theorem full_log {n} (tag : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    ∀ G ∈ [SetsRom.TraceGood p hp n, SetsRom.GoodCand p hp n],
      SetsRom.PrFullLog A (SetsRom.familyVerifier p hp n) (SetsRom.acceptAndBadAt p hp n G) ≤
        logFee (Q + SetsRom.QV p hp (depth n)) (price (subtotal p hp (depth n))) := by
  have bound := fun x h => (SetsFull.group_discount p hp tag x h).trans (paid p hp tag)
  intro G mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact priced_rom_of_certificate p hp tag _ (SetsFull.cert p hp n)
      (SetsFull.cert_start p hp tag) _ bound A Q hA
  · exact priced_rom_of_certificate p hp tag _ (SetsFull.candidateCert p hp tag)
      (SetsFull.cert_start p hp tag) _ bound A Q hA
end

open LeanVM LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params LeanVM.RpmVcv
open MldsaGkr.Verifier (Digest)
open MldsaGkr.Extraction (romStepC experiment_cache detRunT rpmRunT_le_det postGT gameGT
  detRunT_evalDistEq duplex_postGT isWeightBound_gameGT)
open MldsaGkr.Extraction.SetsBase.Scheduled
open MldsaGkr.Extraction.SetsFull.Scheduled

noncomputable def innerRom (n Q : ℕ) : ℝ≥0∞ :=
  let d := depth n
  let v := SetsRom.QV p hp d
  logFee (Q + v) (price (subtotal p hp d)) + WhirExt.liftErrorS (Profiles.schedule (variant p hp) d) +
    (v : ℝ≥0∞) * (rootCount p hp d * (2^256 : ℝ≥0∞)⁻¹)

theorem priced_inner_partI_logged2 {n : ℕ} (tag : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (SetsRom.familyVerifier p hp n)}[
      SetsRom.acceptAndBadAt p hp n (SetsRom.TraceGood p hp n)
        ((w.1.1, w.2.1), w.2.2)] ≤
      logFee (Q + SetsRom.QV p hp (depth n)) (price (subtotal p hp (depth n))) := by
  have full := full_log p hp tag A Q hA _ List.mem_cons_self
  change Pr{let z ← logExperiment A (SetsRom.familyVerifier p hp n)}[
    SetsRom.acceptAndBadAt p hp n (SetsRom.TraceGood p hp n) z] ≤ _ at full
  rw [logExperiment_eq_logged2, prEvent_map] at full
  exact full

theorem priced_innerExtract_logged2 (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (SetsRom.familyVerifier p hp n)}[w.2.1 = true ∧
      ¬ GoodOut p n w.1.1.1 (extractIn p hp D (depth n)
        w.1.1.1 (lookH w.1.2) (Extraction.supportKeys (lookH w.1.2)) (lookF w.1.2) w.1.1.2)] ≤
      innerRom p hp n Q := by
  let V := SetsRom.familyVerifier p hp n
  have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
  have hV := SetsRom.queryBound p hp tag
  have h₁ := priced_inner_partI_logged2 p hp tag A Q hA
  have h₂ := prEvent_logged2_noBadOKI_le p hp A V _ hV D n ok Prod.fst Prod.snd
  have h₃ := prEvent_logged2_rootsI_le p hp A V _ hV (depth n) Prod.fst Prod.snd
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
  exact bad (extractIn_valid p hp D tag hf (not_not.mp hprefix) replay run nb roots
    (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover (keysCover_lookH _))))

theorem priced_innerExtract_rom (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n) (A : OracleComp KeccakCalls (Digest × Proof))
    (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let z ← (simulateQ KeccakCalls.randomOracle A).run ∅ >>=
        romStepC (SetsRom.familyVerifier p hp n)}[BreaksIn p hp D n z] ≤ innerRom p hp n Q := by
  rw [experiment_cache, prEvent_map]
  exact priced_innerExtract_logged2 p hp D n tag A Q hA

theorem priced_innerExtract_coins (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    {X : OracleComp (unifSpec + KeccakCalls) (Digest × Proof)} {Q : ℕ}
    (hX : Common.QueryCostAtMost X hashCalls Q) :
    Pr{let z ← (simulateQ KeccakCalls.romImpl X).run ∅ >>=
        romStepC (SetsRom.familyVerifier p hp n)}[BreaksIn p hp D n z] ≤ innerRom p hp n Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (romStepC (SetsRom.familyVerifier p hp n))
    (BreaksIn p hp D n) X Q hX ∅
  exact hle.trans (priced_innerExtract_rom p hp D n tag A Q hA)

theorem priced_innerExtractRpm_det (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp (Common.permutationOracleSpec KeccakState) (Digest × Proof)) {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detRunT A (SetsRom.familyVerifier p hp n)}[BreaksInT p hp D n z] ≤
      innerRom p hp n Q + rpmError (Q + SetsRom.QV p hp (depth n) * 4) := by
  have cost : ∀ z, Common.QueryCostAtMost (SetsRom.familyVerifier p hp n z) hashBlocks (SetsRom.QV p hp (depth n) * 4) :=
    inner_permCost p hp tag
  rw [(detRunT_evalDistEq A _).prEvent_eq, gameGT]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advRG A)
    (fun _ z ↦ postGT (SetsRom.familyVerifier p hp n) z)
    (fun _ z ↦ duplex_postGT _ (duplexVm_schedule p hp _) z) (Q + SetsRom.QV p hp (depth n) * 4)
    (isWeightBound_gameGT hA cost) (BreaksInT p hp D n)
  exact h1.trans (add_le_add ((romGameT_le_in p hp D n A).trans
    (priced_innerExtract_coins p hp D n tag (isWeightBound_romAdvG hA))) le_rfl)

theorem priced_innerExtractRpm (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Digest × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B (SetsRom.familyVerifier p hp n)}[BreaksInT p hp D n z] ≤
      innerRom p hp n Q + rpmError (Q + SetsRom.QV p hp (depth n) * 4) := by
  obtain ⟨A, hA, hle⟩ := rpmRunT_le_det hB _ (BreaksInT p hp D n)
  exact hle.trans (priced_innerExtractRpm_det p hp D n tag A hA)

theorem priced_innerExtractRpm_public (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n → Bridge.Sets.Record p) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        SetsRom.familyVerifier p hp n (dgOf p n a.1, a.2)}[
      z.1.2 = true ∧ ¬ PublicOut p n z.1.1.1
        (transcriptExtractIn p hp D (depth n) (dgOf p n z.1.1.1) z.2 z.1.1.2)] ≤
      innerRom p hp n Q + rpmError (Q + SetsRom.QV p hp (depth n) * 4) := by
  let f : ((Fin n → Bridge.Sets.Record p) × Proof) → Digest × Proof := fun a ↦ (dgOf p n a.1, a.2)
  have h := priced_innerExtractRpm p hp D n tag (B := f <$> B) (Common.isWeightBound_map f hB)
  rw [runAdversaryThen_map, prEvent_map] at h
  exact (prEvent_mono _ _ _ fun z ⟨accepted, bad⟩ ↦
    ⟨accepted, fun good ↦ bad (public_or_collision_of_goodOut p hp tag z.1.1.1 good)⟩).trans h

end MldsaGkr.Security128.SetsInner
