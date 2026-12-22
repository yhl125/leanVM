import InnerProver.Coins.Replay
import InnerProver.Coins.Thresholds
import InnerProver.Coins.Transfer

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

open LeanVM
open LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script)

theorem script_shape {β : Type} {R : Commits → β → Bool → Prop}
    {script : Script β} {P : VerifierProgram Bool} (follows : Follows R script P []) :
    ∀ chal, shapedI P (Strategy.ofScript script 0) chal :=
  fun chal ↦ (runFrom_of_follows' _ chal (ofScript_agrees script []) follows).2

-- All three inequalities concern the same recorded run. The indices are fixed
-- before the experiment. They need neither pairwise distinctness nor independence.
theorem script_bounds (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 2^24) (d : Digest256)
    {β : Type} {R : Commits → β → Bool → Prop} (script : Script β)
    (follows : Follows R script (Verifier.program n (generated (depth n)) d) [])
    (indices : Fin (37 * depth n + 114) → ℕ) :
    let p := depth n
    let P := Verifier.program n (generated p) d
    let S := Strategy.ofScript script 0
    let X := tape d P S (2^24)
    let Y := game n d S
    let fuel := ((generated p).levels.length : ℝ≥0∞) * missProb 17 ^ (2^24)
    let coord := ((37*p + 114 : ℕ) : ℝ≥0∞) / 2^192
    let gap := ((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 + rpmError (2^160)
    DuplexVm X [] ∧ Common.QueryCostAtMost X hashBlocks (2^85) ∧
    Common.QueryCostAtMost (X >>= fun r ↦ readBack d P r.1) hashBlocks (2^85) ∧
    Pr{let z ← Y}[z.2.1 = none] ≤ fuel + rpmError (2^160) ∧
    Pr{let z ← Y}[anyZero (List.ofFn indices) z.2] ≤ coord + gap ∧
    Pr{let z ← Y}[z.2.1 = none ∨ anyZero (List.ofFn indices) z.2] ≤ fuel + coord + gap ∧
    fuel + gap < 1 / 2^179 ∧ coord + gap < 1 / 2^115 := by
  intro p P S X Y fuel coord gap
  have tag := (sizeGuard_iff n).mpr ⟨lo,hi⟩
  have hp : depth n ≤ 24 := by have := tag.2; omega
  have hs := script_shape follows
  obtain ⟨hd,hw,hv⟩ := tape_resources tag d S hs
  have hl := levels_eq (depth_ge n) hp
  refine ⟨hd,hw,hv,?_,?_,?_,strict_thresholds (depth_ge n) hp⟩
  · simpa only [fuel,p,hl] using rpm_tape_fuel tag d S hs
  · simpa only [List.length_ofFn] using rpm_draws tag d S hs (List.ofFn indices)
  · simpa only [fuel,p,hl,List.length_ofFn] using rpm_joint tag d S hs (List.ofFn indices)

end MldsaGkr.Prover.Coins
