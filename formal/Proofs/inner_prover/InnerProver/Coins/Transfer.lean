import InnerProver.Coins.Union

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

open LeanVM
open MldsaGkr.Verifier

-- Erasing a returned annotation leaves the entire query tree unchanged.
theorem duplex_of_map {α β : Type} (f : α → β) (X : OracleComp KeccakCalls α)
    (hist : List KeccakState) (h : DuplexVm (f <$> X) hist) : DuplexVm X hist := by
  induction X using OracleComp.inductionOn generalizing hist with
  | pure a => trivial
  | query_bind t k ih =>
    rw [map_bind,duplexVm_query_bind] at h
    rw [duplexVm_query_bind]
    cases t with
    | inl x => exact fun v ↦ ih v hist (h v)
    | inr x => exact ⟨h.1,fun v ↦ ih v _ (h.2 v)⟩

theorem tape_resources {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal) :
    let P := Verifier.program n (generated (depth n)) d
    let X := tape d P S (2^24)
    DuplexVm X [] ∧ Common.QueryCostAtMost X hashBlocks (2^85) ∧
    Common.QueryCostAtMost (X >>= fun r ↦ readBack d P r.1) hashBlocks (2^85) := by
  intro P X
  have he : Prod.fst <$> X = attempt d P S (2^24) := erase_tape _ _ _ _
  obtain ⟨hw,hv⟩ := weights tag d S hs
  refine ⟨duplex_of_map Prod.fst X [] (by rw [he]; exact attempt_duplex _ _ _ _),?_,?_⟩
  · rwa [Common.QueryCostAtMost,← isQueryBound_map_iff _ Prod.fst,he]
  · rw [← he, bind_map_left] at hv
    exact hv

-- One fixed choice and no outside queries. In particular no trial is conditioned
-- on any event of the random permutation or of the independent-oracle game.
theorem transfer {α : Type} (X : OracleComp KeccakCalls α) (hd : DuplexVm X [])
    (hw : Common.QueryCostAtMost X hashBlocks (2^160)) (e : α → Prop) :
    Pr{let z ← detRun (pure ()) (fun _ ↦ X)}[e z.2] ≤
      Pr{let z ← (simulateQ KeccakCalls.randomOracle X).run ∅}[e z.1] + rpmError (2^160) := by
  obtain ⟨A,hA,h⟩ := detRun_le_rom (pure ()) (fun _ ↦ X) (fun _ ↦ hd)
    (Q := 0) (by trivial) (fun _ ↦ hw) (fun z ↦ e z.2)
  rw [no_queries A hA,simulateQ_pure,StateT.run_pure,pure_bind,romStep,prEvent_map,zero_add] at h
  exact h

noncomputable def game (n : ℕ) (d : Digest256) (S : Strategy) : ProbComp (Unit × Recorded) :=
  detRun (pure ()) (fun _ ↦ tape d (Verifier.program n (generated (depth n)) d) S (2^24))

theorem game_le {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal)
    (e : Recorded → Prop) :
    let P := Verifier.program n (generated (depth n)) d
    Pr{let z ← game n d S}[e z.2] ≤
      Pr{let z ← (simulateQ KeccakCalls.randomOracle (tape d P S (2^24))).run ∅}[e z.1] +
      rpmError (2^160) := by
  obtain ⟨hd,hw,_⟩ := tape_resources tag d S hs
  exact transfer _ hd (hw.mono (by decide)) e

theorem rpm_tape_fuel {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal) :
    Pr{let z ← game n d S}[z.2.1 = none] ≤
      ((3 + depth n / 4 : ℕ) : ℝ≥0∞) * missProb 17 ^ (2^24) + rpmError (2^160) :=
  (game_le tag d S hs (fun r ↦ r.1 = none)).trans (add_le_add (rom_tape_fuel tag d S) le_rfl)

theorem rpm_draws {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal)
    (indices : List ℕ) :
    Pr{let z ← game n d S}[anyZero indices z.2] ≤
      indices.length / (2 : ℝ≥0∞)^192 + (((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 + rpmError (2^160)) := by
  rw [← add_assoc]
  exact (game_le tag d S hs (anyZero indices)).trans (add_le_add (rom_draws tag d S indices) le_rfl)

theorem rpm_draw {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal) (i : ℕ) :
    Pr{let z ← game n d S}[zeroAt i z.2] ≤
      1 / (2 : ℝ≥0∞)^192 + (((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 + rpmError (2^160)) := by
  simpa [anyZero] using rpm_draws tag d S hs [i]

theorem rpm_joint {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal)
    (indices : List ℕ) :
    Pr{let z ← game n d S}[z.2.1 = none ∨ anyZero indices z.2] ≤
      ((3 + depth n / 4 : ℕ) : ℝ≥0∞) * missProb 17 ^ (2^24) +
      indices.length / (2 : ℝ≥0∞)^192 + (((2^160 : ℕ) : ℝ≥0∞)^2 / 2^576 + rpmError (2^160)) := by
  rw [← add_assoc]
  exact (game_le tag d S hs (fun r ↦ r.1 = none ∨ anyZero indices r)).trans
    (add_le_add (rom_joint tag d S indices) le_rfl)

end MldsaGkr.Prover.Coins
