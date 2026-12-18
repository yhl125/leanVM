import MldsaGkr.Extraction.Scheduled.AdaptiveDefs

namespace MldsaGkr.Extraction.Scheduled
open LeanVM LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Rom
open LeanVM.Protocol.Whir.Sound LeanVM.RpmVcv OracleComp OracleSpec
open MldsaGkr.Bridge.StatementTree (Record)
open scoped ENNReal

private theorem prEvent_le_sum_by_tag {α ι : Type} [Fintype ι] (mx : ProbComp α) (p : α → Prop)
    (tag : α → ι) (b : ι → ℝ≥0∞)
    (h : ∀ i, Pr{let z ← mx}[tag z = i ∧ p z] ≤ b i) :
    Pr{let z ← mx}[p z] ≤ ∑ i, b i := by
  have cover := prEvent_exists_le mx (fun i z ↦ tag z = i ∧ p z)
  exact (prEvent_mono _ _ _ fun z hz ↦ ⟨tag z, rfl, hz⟩).trans
    (cover.trans (Finset.sum_le_sum fun i _ ↦ h i))

theorem innerExtractRpm_adaptive_sum (D : ExactDecoder)
    {A : OracleComp Common.RandomPermutationOracles AdaptiveOutput}
    {Q : ℕ} (hA : Common.QueryCostAtMost A Common.permutationCallCost Q) :
    adaptiveFailure D A ≤
      ∑ i : Fin (2 ^ 24), (epsRomIn (i.val + 1) Q +
        rpmError (Q + QV (generated (depth (i.val + 1))) * 4)) := by
  unfold adaptiveFailure
  apply prEvent_le_sum_by_tag _ _ (fun z ↦ z.1.1.1)
  intro i
  let project (a : AdaptiveOutput) : (Fin (i.val + 1) → Record) × Proof :=
    if e : a.1 = i then e ▸ a.2 else (fun _ ↦ Bridge.StatementTree.dummy, [])
  have tag := (sizeGuard_iff (i.val + 1)).mpr ⟨Nat.succ_pos _, i.isLt⟩
  have fixed := innerExtractRpm_public D _ tag (Common.isWeightBound_map project hA)
  rw [runAdversaryThen_map, prEvent_map] at fixed
  refine le_trans ?_ fixed
  unfold runAdversaryThen
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ ?_
  rintro ⟨⟨j, rows, proof⟩, perms, transcript⟩
  simp only [bind_pure_comp, prEvent_map]
  by_cases e : j = i
  · subst j
    simp only [project, dite_eq_left rfl, adaptiveV]
    exact prEvent_mono _ _ _ fun _ h ↦ h.2
  · simp [e]

end MldsaGkr.Extraction.Scheduled
