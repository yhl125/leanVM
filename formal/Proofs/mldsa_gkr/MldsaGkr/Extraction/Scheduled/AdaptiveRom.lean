import MldsaGkr.Extraction.Scheduled.AdaptiveRom.Certificate
import MldsaGkr.Extraction.Scheduled.AdaptiveRom.Bounds

namespace MldsaGkr.Extraction.Scheduled
open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Rom
open LeanVM.Protocol.Whir.Sound LeanVM.RpmVcv OracleComp OracleSpec
open MldsaGkr.Bridge.StatementTree (Record)
open scoped ENNReal

/-- For adaptive counts use the common bound for every depth. The largest
verifier query budget need not occur at the most expensive message price. -/
noncomputable def adaptiveLogBound (QA : ℕ) : ℝ≥0∞ :=
  let T := QA + QV (generated 24)
  T * (2⁻¹ ^ 128 + ((5*T : Nat) : ℝ≥0∞) / 2^256)

namespace Adaptive
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd.Sound MldsaGkr.Verifier
attribute [local irreducible] instFintypeDigest instFintypeKState

variable (G : ℕ → Digest256 → List Ev → Prop)

private noncomputable def bad (z : Digest256 × Proof) (l : Log) : Prop :=
  let i := proofTag z.2
  Fail (Proof.Rom.innerSeeds 1 4) l ∨
  Compile.Rom.verify (lookH l) (lookF l) (Proof.Rom.innerSeed z.1) (fixed i z.1) z.2 ≠
    some true ∨ ¬ G (count i) z.1 (replayHistory (count i) (scheduleFor (count i)) z l)

private theorem family_eq :
    verifierFam (Proof.Rom.innerSeeds 1 4) (guardedFamily combined) =
      fun z ↦ verifier (proofTag z.2, z) := by
  funext z
  simp only [verifierFam, Proof.Rom.innerSeeds, family_node, verifierComp]
  exact verify_eq _ _ _ _

/-- Compare continuations from the same prover log. A mismatched report cannot accept. -/
private theorem project (A : OracleComp KeccakCalls Output) :
    Pr{let z ← logExperiment A verifier}[
      acceptAndBadAt (count z.1.1.1) (scheduleFor (count z.1.1.1))
        (G (count z.1.1.1)) ((z.1.1.2, z.1.2), z.2)] ≤
    Pr{let z ← logExperiment (Prod.snd <$> A)
        (verifierFam (Proof.Rom.innerSeeds 1 4) (guardedFamily combined))}[
      z.1.2 = true ∧ bad G z.1.1 z.2] := by
  rw [family_eq]
  simp only [logExperiment_eq_logged2, prEvent_map, logged2, simulateQ_map, StateT.run_map,
    bind_map_left]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ ?_
  rintro ⟨⟨i, d, π⟩, l⟩
  simp only [prEvent_map]
  by_cases e : proofTag π = i
  · subst i
    exact le_rfl
  refine le_trans (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le zero_le
  intro z hz h
  have hv := (simulateQ_look_of_mem_support _ _ _ hz).2 _ (List.prefix_refl _)
  rw [verifier, familyVerifier, simulateQ_verify, show z.1 = true from h.1] at hv
  obtain ⟨rest, hp⟩ := (first_of_accept (i := i) (d := d) hv).1
  exact e (by simp only [proofTag, hp, selectTag_encode])

private theorem compile (C : ∀ i d, CertG (fixed i d) (G (count i) d))
    (init : ∀ i d, (C i d).D [])
    (bound : ∀ i d h, (2 : ℝ≥0∞)⁻¹ ^ min (Compile.grindBits h) 64 * (C i d).ε h ≤
      (2 : ℝ≥0∞)⁻¹ ^ 128)
    (A : OracleComp KeccakCalls Output) (QA : ℕ) (hA : IsTotalQueryBound A QA) :
    Pr{let z ← logExperiment A verifier}[
      acceptAndBadAt (count z.1.1.1) (scheduleFor (count z.1.1.1))
        (G (count z.1.1.1)) ((z.1.1.2, z.1.2), z.2)] ≤ adaptiveLogBound QA := by
  let C' := fun d ↦ glue (fun i ↦ C i d) (fun i ↦ init i d)
  have price := family_discount C' (fun d ↦
    glue_discount _ (fun i ↦ init i d) fun i ↦ bound i d)
  have mapped : IsTotalQueryBound (Prod.snd <$> A) QA :=
    (isQueryBound_map_iff A Prod.snd QA _ _).mpr hA
  apply (project G A).trans
  refine le_trans (romSound_logG _ (familyCert C') (Proof.Rom.innerSeeds 1 4)
    (family_root combined) combined_rows _ price _ QA mapped (QV (generated 24))
    (by
      rw [family_eq]
      exact fun z ↦ cost _) (bad G) ?_) ?_
  · intro z l hf hv hb
    change Compile.Rom.verify _ _ (Proof.Rom.innerSeed z.1)
      (nodeAt _ (innerRoot z.1)) _ = _ at hv
    rw [family_node] at hv
    have run := hv
    rw [verify_eq] at run
    rcases hb with fail | reject | wrong
    · exact (hf fail).elim
    · exact (reject run).elim
    constructor
    · refine ⟨innerRoot z.1, ?_, le_rfl, (family_root combined z.1).2.1, ?_⟩
      · change innerRoot z.1 <+: extractedFrom (lookH l) (lookF l) (Proof.Rom.innerSeed z.1)
          (nodeAt _ (innerRoot z.1)) (innerRoot z.1) z.2
        rw [family_node, extractedFrom_eq _ _ _ _ _ _ hv]
        exact List.prefix_append ..
      · change anyD C' (innerRoot z.1)
        simpa only [List.append_nil] using (anyD_iff C' z.1 []).mpr rfl
    · rintro ⟨d, h, he, ok⟩
      change extractedFrom (lookH l) (lookF l) (Proof.Rom.innerSeed z.1)
        (nodeAt _ (innerRoot z.1)) (innerRoot z.1) _ = innerRoot d ++ h at he
      rw [family_node, extractedFrom_eq _ _ _ _ _ _ hv, history_eq] at he
      obtain rfl := innerRoot_eq_of_prefix ⟨_, he.symm⟩ (List.prefix_append _ _)
      obtain ⟨t, ht⟩ := (first_of_accept run).2
      rw [← List.append_cancel_left he, ht] at ok
      apply wrong
      change G _ _ (extractedHistory _ _ _ (fixed (proofTag z.2) z.1) z.2)
      rw [ht]
      simpa only [onRead, selectTag_encode] using ok
  · unfold adaptiveLogBound
    dsimp only
    rw [failBound_of_offs_nil (σ := Proof.Rom.innerSeeds 1 4) rfl,mul_add _ ((2:ℝ≥0∞)⁻¹ ^ 128)]
    apply add_le_add le_rfl
    rw [show (2:ℝ≥0∞)^256 = 2 * 2^255 by rw [pow_succ,mul_comm],← mul_div_assoc,
      ← Nat.cast_mul,← ENNReal.mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    apply ENNReal.div_le_div_right
    rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by simp, ← Nat.cast_mul]
    apply Nat.cast_le.mpr
    generalize QA + QV (generated 24) = t
    rcases t with _|t
    · norm_num
    · nlinarith

end Adaptive

open Adaptive in
/-- One full-log charge for the count, digest and proof chosen after all prover queries. -/
theorem rom_full_log_adaptive
    (A : OracleComp KeccakCalls (Fin (2 ^ 24) × Digest256 × Proof))
    (QA : ℕ) (hA : IsTotalQueryBound A QA)
    (G : ℕ → Digest256 → List Ev → Prop)
    (hG : G ∈ [fun n ↦ TraceGood n (scheduleFor n), fun n ↦ GoodCand n (scheduleFor n)]) :
    Pr{let z ← logExperiment A fun a ↦
        MldsaGkr.familyVerifier (a.1.val + 1) (scheduleFor (a.1.val + 1)) a.2}[
      acceptAndBadAt (z.1.1.1.val + 1) (scheduleFor (z.1.1.1.val + 1))
        (G (z.1.1.1.val + 1)) ((z.1.1.2, z.1.2), z.2)] ≤
      adaptiveLogBound QA := by
  have hs (i : Tag) : Checked (depth (count i)) (scheduleFor (count i)) :=
    (schedule i).symm ▸ checked i
  have start (i : Tag) (d) : (cert (count i) (scheduleFor (count i)) d).D [] :=
    cert_start (header_of_tag (valid i).2) (hs i)
  have price (i : Tag) (d h) :=
    (group_discount _ (valid i).1 (header_of_tag (valid i).2) _ (hs i) d h).trans
      (sharp_margin _ (valid i).1 (valid i).2 _ (hs i))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl
  · exact compile (fun n ↦ TraceGood n (scheduleFor n))
      (fun i ↦ cert (count i) (scheduleFor (count i))) start price A QA hA
  · exact compile (fun n ↦ GoodCand n (scheduleFor n))
      (fun i ↦ candidateCert (hs i)) start price A QA hA

end MldsaGkr.Extraction.Scheduled
