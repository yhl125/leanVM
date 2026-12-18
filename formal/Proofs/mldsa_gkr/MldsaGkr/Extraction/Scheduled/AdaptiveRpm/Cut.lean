import MldsaGkr.Extraction.Scheduled.AdaptiveRpm.Lift

namespace MldsaGkr.Extraction.Scheduled.Adaptive
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

/-- Each new hash answer can hit only the roots fixed by this output and prover log. -/
private theorem roots_bound (A : OracleComp KeccakCalls Output) :
    Pr{let w ← logged2 A verifier}[
      RootsAnsweredI (level w.1.1) (digest w.1.1) (proof w.1.1) w.1.2 w.2.2] ≤
      QV (generated 24) * (rootCount 24 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  unfold logged2
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w _ ↦ ?_
  rw [prEvent_map]
  let R := replayRootsI (level w.1) (digest w.1) (proof w.1) w.2
  have hR : R.length ≤ rootCount 24 :=
    (length_replayRootsI_le ..).trans (maxima (depth_ge _) (cap w.1.1)).2
  have hsum : ∑ u : Digest256, ind (u ∈ R) ≤ rootCount 24 := by
    rw [← Finset.sum_subset (Finset.subset_univ R.toFinset)
          (fun u _ hu ↦ ind_of_not (mt List.mem_toFinset.mpr hu)),
      Finset.sum_congr rfl fun u hu ↦ ind_of (List.mem_toFinset.mp hu)]
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (List.toFinset_card_le R).trans hR
  let Φ (l : Log) := ind (∃ r ∈ R, ∃ x, .inl (x, r) ∈ l.drop w.2.length)
  have step (l : Log) (e : Entry) (x : Bytes) (r : Digest256)
      (h : .inl (x, r) ∈ (l ++ [e]).drop w.2.length) :
      .inl (x, r) ∈ l.drop w.2.length ∨ .inl (x, r) = e := by
    rw [List.drop_append] at h
    exact (List.mem_append.mp h).imp_right fun h ↦
      List.mem_singleton.mp (List.mem_of_mem_drop h)
  have fresh : LogFreshStepBound Φ (rootCount 24 * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun l t _ ↦ ?_, fun l t _ ↦ ?_⟩
    · have hit (u : Digest256) : Φ (l ++ [.inl (t, u)]) ≤ ind (u ∈ R) + Φ l := by
        refine (ind_mono ?_).trans (ind_or_le _ _)
        rintro ⟨r, hr, x, hx⟩
        rcases step _ _ _ _ hx with hx | eq
        · exact Or.inr ⟨r, hr, x, hx⟩
        · cases eq
          exact Or.inl hr
      rw [add_comm]
      refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hit u) _).trans ?_
      rw [avg_add_const, card_digest, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      gcongr
    · refine (avg_le_of_le fun u ↦ ind_mono ?_).trans le_self_add
      rintro ⟨r, hr, x, hx⟩
      exact ⟨r, hr, x, (step _ _ _ _ hx).resolve_right (by simp)⟩
  refine (prEvent_run_loggedRO_le_of_freshStepBound fresh _ _ (cost w.1) w.2
    (fun _ l ↦ RootsAnsweredI (level w.1) (digest w.1) (proof w.1) w.2 l)
    (fun _ _ h ↦ (ind_of h).ge)).trans ?_
  rw [show Φ w.2 = 0 by simp [Φ, ind], zero_add]

private theorem trace_bound (A : OracleComp KeccakCalls Output) {Q : ℕ}
    (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A verifier}[
      acceptAndBadAt (count w.1.1.1) (scheduleFor (count w.1.1.1))
        (TraceGood (count w.1.1.1) (scheduleFor (count w.1.1.1)))
        ((w.1.1.2, w.2.1), w.2.2)] ≤
      ((Q + QV (generated 24) : ℕ) : ℝ≥0∞) *
        (2⁻¹ ^ 128 + ((5 * (Q + QV (generated 24)) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have h := rom_full_log_adaptive A Q hA (fun n ↦ TraceGood n (scheduleFor n)) List.mem_cons_self
  rw [logExperiment_eq_logged2, prEvent_map] at h
  exact h

/-- Only the prover cache supplies extracted words. The verifier extends the same two oracles. -/
theorem logged_bound (D : ExactDecoder) (A : OracleComp KeccakCalls Output) {Q : ℕ}
    (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A verifier}[w.2.1 = true ∧
      ¬ GoodOut (count w.1.1.1) (digest w.1.1)
        (extractIn D (level w.1.1) (digest w.1.1) (lookH w.1.2)
          (Extraction.supportKeys (lookH w.1.2)) (lookF w.1.2) (proof w.1.1))] ≤
      errorWithLift Q 24 (2⁻¹ ^ 173) := by
  apply (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add (trace_bound A hA)
      (lift_bound A D))) (roots_bound A)))
  rintro ⟨⟨a, l₀⟩, b, l⟩ ⟨accepted, bad⟩
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨⟨hfull, hpre, noLift⟩, roots⟩ := hn
  rw [schedule] at hfull
  have good := not_or.mp (fun h ↦ hfull ⟨accepted, h⟩)
  have hf := good.1
  have hv := not_ne_iff.mp (not_or.mp good.2).1
  have run := not_not.mp (not_or.mp good.2).2
  have hp := not_not.mp hpre
  have nb := Classical.byContradiction fun h ↦ noLift ⟨hf, h⟩
  exact bad (extractIn_valid D (valid a.1) hf hp hv run nb roots
    (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover (keysCover_lookH _))))

end MldsaGkr.Extraction.Scheduled.Adaptive
