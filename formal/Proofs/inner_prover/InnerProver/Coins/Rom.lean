import InnerProver.Coins.Schedule

namespace MldsaGkr.Prover.Coins
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound (Moves moves_whirLevels_le)
open LeanVM.Protocol.Whir.Complete LeanVM.Prover OracleComp OracleSpec
open scoped ENNReal

abbrev Moves17 {α : Type} := @Moves α (· ≤ 17) True (fun _ ↦ True) (fun _ ↦ False)

theorem ordinary_bounds {α : Type} {ops : List Op} {v : VerifierProgram α}
    (h : Fits (fun _ ↦ True) ops v) (ho : ops.all ordinary = true) :
    Moves17 v ∧ Costs 35 v (4 * ops.length) (fun _ ↦ True) := by
  induction h with
  | ret | fail => exact ⟨trivial,trivial⟩
  | work | commit | query => contradiction
  | read _ ih =>
    have rest := (Bool.and_eq_true _ _).mp ho |>.2
    exact ⟨fun x ↦ (ih x rest).1, by simp; omega, fun x ↦
      (ih x rest).2.mono (by simp; omega) (fun _ h ↦ h)⟩
  | draw _ ih =>
    have rest := (Bool.and_eq_true _ _).mp ho |>.2
    exact ⟨fun x ↦ (ih x rest).1, by simp, fun x ↦
      (ih x rest).2.mono (by simp; omega) (fun _ h ↦ h)⟩

attribute [local irreducible] Moves Costs reducedClaims whirLevels in

theorem program_bounds {n : ℕ} (tag : validCount n) (d : Digest256) :
    Moves17 (Verifier.program n (generated (depth n)) d) ∧
    CostLE 35 (Verifier.program n (generated (depth n)) d) (2^18) := by
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; omega
  obtain ⟨ho,hq,hh,hd,hcost⟩ := schedule_checks lo hi
  obtain ⟨hm,hc⟩ := ordinary_bounds (reductionsFit n _ lo d) ho
  have pos : ∀ l ∈ config (generated (depth n)), l.queries ≠ 0 :=
    fun l hl ↦ by simpa using List.all_eq_true.mp hq l hl
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  obtain ⟨lv,rest,hl,hk,hr⟩ := root_geometry hs
  have rm : Moves17 (root (generated (depth n))) := by
    rw [root,hl]
    exact Moves.commitP trivial _ _ _
  have rc : Costs 35 (root (generated (depth n))) 2 (fun _ ↦ True) := by
    rw [root,hl]
    exact Costs.commitP _ (by unfold levelHeight; rw [hk,hr]; omega) (by rw [hk]; decide)
  have sc : Costs 35 (shapeFrag n (depth n)) 4 (fun _ ↦ True) := by
    unfold shapeFrag
    exact Costs.seq (Costs.readN _) (fun _ _ ↦ (Costs.require _).mono le_rfl fun _ _ ↦ trivial) le_rfl
  constructor
  · unfold Verifier.program
    refine Moves.seq' (Moves.require _) fun _ _ ↦ Moves.seq' (shapeMoves 17 n _).liftTrue fun _ _ ↦
      Moves.seq' rm fun _ _ ↦ Moves.seq' hm fun cs _ ↦ Moves.seq' (Q := fun _ ↦ True) ?_ fun _ _ ↦ Moves.pure trivial
    unfold plainOpening
    exact Moves.seq' (Moves.require _) fun _ _ ↦ Moves.seq' Moves.sampleE fun _ _ ↦
      moves_whirLevels_le (by decide) _ _ _ _ _ pos _
  · unfold Verifier.program CostLE
    refine Costs.seq (Costs.require (n := 0) (validCount n)) (fun _ _ ↦ ?_) (by omega)
    refine Costs.seq sc (fun _ _ ↦ Costs.seq rc (fun _ _ ↦ Costs.seq hc (fun cs _ ↦ ?_) ?_) ?_) ?_
    · have oc : Costs 35 (plainOpening (generated (depth n)) cs)
          (4 + whirCost 35 (16+depth n) (config (generated (depth n)))) (fun _ ↦ True) := by
        unfold plainOpening
        refine Costs.seq (Costs.require (n := 0) _) (fun _ _ ↦ ?_) (by omega)
        rw [Nat.sub_zero]
        exact Costs.bind' Costs.sampleE fun _ _ ↦ costs_whirLevels _ _ _ _ _ _ _ rfl hh hd
      exact Costs.seq oc (fun _ _ ↦ Costs.ret' trivial) (by unfold quarters at hcost; omega)
    all_goals unfold quarters at hcost; omega

end MldsaGkr.Prover.Coins
