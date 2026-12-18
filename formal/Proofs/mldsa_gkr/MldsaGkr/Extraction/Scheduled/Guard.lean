import MldsaGkr.Soundness.EveryN
import LeanVM.Protocol.Rpm.Generic

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open LeanVM LeanVM.RpmVcv LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

theorem program_eq_executable (n : ℕ) (d : Digest) :
    MldsaGkr.program n (scheduleFor n) d = Verifier.program n (generated (depth n)) d := by
  by_cases h : 40 + depth n ≤ 64
  · rw [scheduleFor, ite_eq_left h, program_eq_verifier]
  · rw [MldsaGkr.program_off_tag h, Verifier.program_off_tag (.inr (lt_of_not_ge
      (fun hc ↦ h ((tag_iff_count n).mpr hc))))]

theorem program_invalid {n : ℕ} (invalid : ¬ validCount n) (d : Digest) :
    MldsaGkr.program n (scheduleFor n) d = .fail := by
  rw [program_eq_executable]
  apply Verifier.program_off_tag
  rw [sizeGuard_iff] at invalid
  lia

private theorem verifier_off_guard {n : ℕ} (invalid : ¬ validCount n) (z : Digest × Proof) :
    MldsaGkr.familyVerifier n (scheduleFor n) z =
      (fun _ ↦ false) <$> (Proof.Rom.innerSeed z.1).run callKeccak256 callKeccakF1600 := by
  rw [MldsaGkr.familyVerifier, verifierComp, Compile.Rom.verify,
    program_invalid invalid]
  simp only [runProofWithHash, Compile.runWithHash, pure_bind, bind_pure_comp]

theorem rom_accept_off_guard {n : ℕ} (invalid : ¬ validCount n)
    (A : OracleComp KeccakCalls (Digest × Proof)) :
    PrFullLog A (MldsaGkr.familyVerifier n (scheduleFor n)) (fun z ↦ z.1.2 = true) = 0 := by
  exact reject_full_log (n := n) _ (program_invalid invalid) A _ (fun _ h ↦ h)

theorem rpm_accept_off_guard {n : ℕ} (invalid : ¬ validCount n)
    (B : OracleComp Common.RandomPermutationOracles (Digest × Proof)) :
    Pr{let z ← runAdversaryThen B (MldsaGkr.familyVerifier n (scheduleFor n))}[z.1.2 = true] = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz accepted
  simp only [runAdversaryThen, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨w, _, v, hv, rfl⟩ := hz
  rw [verifier_off_guard invalid, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    support_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  contradiction

end MldsaGkr.Extraction.Scheduled
