import InnerProver.Coins.Draw

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

open MldsaGkr.Verifier

-- A fixed list, possibly with repetitions. An unreached squeeze has no value.
def anyZero (indices : List ℕ) (r : Recorded) : Prop := ∃ i ∈ indices, zeroAt i r

theorem live_union (d : Digest256) (S : Strategy) {P : VerifierProgram Bool}
    (hm : Moves17 P) {f : ℕ} (hf : f ≤ 2^64) (indices : List ℕ) :
    live (tape d P S f) [] (anyZero indices) ≤ indices.length / (2 : ℝ≥0∞)^192 := by
  induction indices with
  | nil => exact live_never _ _ (by simp [anyZero])
  | cons i is ih =>
    rw [List.length_cons,Nat.cast_succ,ENNReal.add_div,add_comm]
    refine le_trans (prEvent_mono _ _ _ ?_) ((prEvent_or_le _ _ _).trans
      (add_le_add (live_draw d S hm hf i) ih))
    rintro z ⟨hc,j,hj,hz⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Or.inl ⟨hc,hz⟩
    · exact Or.inr ⟨hc,j,hj,hz⟩

-- This conclusion uses the generated cost, even for a strategy which stops early.
theorem tape_queries {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy) :
    (tape d (Verifier.program n (generated (depth n)) d) S (2^24)).IsTotalQueryBound (2^160) := by
  rw [IsTotalQueryBound, ← isQueryBound_map_iff _ Prod.fst, erase_tape]
  have hQ := isTotalQueryBound_bind (isTotalQueryBound_seedRun (Proof.Rom.innerSeed d))
    fun seed ↦ isTotalQueryBound_proveM (program_bounds tag d).2 S seed (2^24)
  exact hQ.mono (by change 1 + 2^18 * proverFactor 35 (2^24) ≤ 2^160; decide)

theorem rom_draws {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (indices : List ℕ) :
    let P := Verifier.program n (generated (depth n)) d
    Pr{let z ← (simulateQ KeccakCalls.randomOracle (tape d P S (2^24))).run ∅}[anyZero indices z.1] ≤
      indices.length / (2 : ℝ≥0∞)^192 + ((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 := by
  intro P
  rw [prEvent_run_randomOracle_eq_loggedRO _ (fun r _ ↦ anyZero indices r)]
  have h := live_union d S (program_bounds tag d).1 (f := 2^24) (by decide) indices
  refine le_trans (prEvent_mono _ _ _ ?_) ((prEvent_or_le _ _ _).trans
    (add_le_add h (collision_bound _ (tape_queries tag d S))))
  intro z hz
  by_cases hc : Clean z.2
  · exact Or.inl ⟨hc,hz⟩
  · exact Or.inr hc

theorem rom_tape_fuel {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy) :
    let P := Verifier.program n (generated (depth n)) d
    Pr{let z ← (simulateQ KeccakCalls.randomOracle (tape d P S (2^24))).run ∅}[z.1.1 = none] ≤
      ((3 + depth n / 4 : ℕ) : ℝ≥0∞) * missProb 17 ^ (2^24) := by
  intro P
  have h := fuel_bound tag d S
  dsimp only at h
  rw [← erase_tape,simulateQ_map,StateT.run_map,prEvent_map] at h
  exact h

theorem rom_joint {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (indices : List ℕ) :
    let P := Verifier.program n (generated (depth n)) d
    Pr{let z ← (simulateQ KeccakCalls.randomOracle (tape d P S (2^24))).run ∅}[
      z.1.1 = none ∨ anyZero indices z.1] ≤
      ((3 + depth n / 4 : ℕ) : ℝ≥0∞) * missProb 17 ^ (2^24) +
      indices.length / (2 : ℝ≥0∞)^192 + ((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 := by
  intro P
  rw [add_assoc]
  exact (prEvent_or_le _ _ _).trans (add_le_add (rom_tape_fuel tag d S) (rom_draws tag d S indices))

end MldsaGkr.Prover.Coins
