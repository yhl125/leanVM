import MldsaGkr.Extraction.Scheduled.AdaptiveRom

namespace MldsaGkr.Extraction.Scheduled.Adaptive
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound OracleComp OracleSpec Finset
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

abbrev level (a : Output) := depth (count a.1)
abbrev digest (a : Output) := a.2.1
abbrev proof (a : Output) := a.2.2

private theorem weights (w : Output × Log) :
    ∑ i ∈ nbIndicesI (level w.1) digest proof w, nbWeightsI (level w.1) digest proof w i ≤
      (2 : ℝ≥0∞)⁻¹ ^ 173 := by
  cases hd : nbDataI (level w.1) (digest w.1) (proof w.1) w.2 with
  | none => simp [nbIndicesI, hd]
  | some d =>
    simp only [nbIndicesI, nbWeightsI, hd]
    apply (sum_weightI_le (depth_ge _) (cap w.1.1) (checked w.1.1) hd).trans
    exact WhirExt.liftErrorS_le (depth_ge _) (cap w.1.1)

theorem lift_bound (A : OracleComp KeccakCalls Output) (D : ExactDecoder) :
    Pr{let w ← logged2 A verifier}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail (Proof.Rom.innerSeeds (count w.1.1.1) (level w.1.1)) w.2.2 ∧
        ¬ NoBadOKI D (count w.1.1.1) (digest w.1.1) (proof w.1.1) w.1.2 w.2.2)] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 173 := by
  refine (prEvent_mono _ _ _ ?_).trans (prEvent_logged2_grindTargetsOn_le A verifier _ cost
    (fun w ↦ nbIndicesI (level w.1) digest proof w)
    (fun w ↦ nbTargetsI D (level w.1) digest proof w)
    (fun w _ e _ _ _ h ↦ (targetI_spec (depth_ge _) (cap w.1.1) (checked w.1.1) h).1 e) (fun w _ _ _ _ h ↦ (targetI_spec (depth_ge _) (cap w.1.1) (checked w.1.1) h).2.1)
    (fun w ↦ nbWeightsI (level w.1) digest proof w)
    (fun w _ _ _ _ h ↦ (targetI_spec (depth_ge _) (cap w.1.1) (checked w.1.1) h).2.2) _ weights)
  rintro ⟨⟨a, l₀⟩, b, l⟩ (h | ⟨hf, hnb⟩)
  · exact Or.inl h
  by_cases hpre : l₀ <+: l
  swap
  · exact Or.inl hpre
  right
  simp only [NoBadOKI, not_forall] at hnb
  obtain ⟨u, seed, tr, s', hx, hseed, hrep, hnb⟩ := hnb
  obtain ⟨u', t, hu', -, ht, -⟩ :=
    extractorReplayI_cut (depth_ge _) (cap a.1) (checked a.1) hpre hseed hrep
  rw [hx] at hu'
  cases hu'
  have hd : nbDataI (level a) (digest a) (proof a) l₀ =
      some ⟨startOnI (digest a) (proof a), u, t⟩ := by
    simp only [nbDataI, Option.bind_some, hx, ht, Option.map_some]
  have htgt : nbTargetsI D (level a) digest proof (a, l₀) =
      (⟨startOnI (digest a) (proof a), u, t⟩ : NBDataI).target (level a) D (wordsOfI l₀ u) := by
    funext l i
    simp only [nbTargetsI, hd, Option.bind_some]
  dsimp only
  rw [htgt]
  exact hitPast_of_not_noBadI D (depth_ge _) (cap a.1) (checked a.1) hf
    hpre hd hseed hrep hnb

end MldsaGkr.Extraction.Scheduled.Adaptive
