import MldsaGkr.Extraction.Scheduled.Guard
import MldsaGkr.Soundness.SetsFull.EveryN

namespace MldsaGkr.Extraction.SetsFull.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.Protocol.Rom LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

theorem program_eq_executable (n : ℕ) (d : Digest) :
    (Soundness.SetsRom.programG p hp n d).bind (fun r => .ret r.1) =
      Verifier.Sets.program (variant p hp) n d :=
  Soundness.SetsRom.program_eq_verifier p hp n d

alias program_invalid := Soundness.SetsFull.program_invalid

private theorem verifier_off_guard {n : ℕ} (invalid : ¬ Verifier.Sets.validCount (variant p hp) n) (z : Digest × Proof) :
    Soundness.SetsRom.familyVerifier p hp n z =
      (fun _ ↦ false) <$> (Proof.Rom.Sets.innerSeed p hp z.1).run callKeccak256 callKeccakF1600 := by
  rw [Soundness.SetsRom.familyVerifier, verifierComp, Compile.Rom.verify,
    program_invalid p hp invalid]
  simp only [runProofWithHash, Compile.runWithHash, pure_bind, bind_pure_comp]

theorem rom_accept_off_guard {n : ℕ} (invalid : ¬ Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp KeccakCalls (Digest × Proof)) :
    Soundness.SetsRom.PrFullLog A (Soundness.SetsRom.familyVerifier p hp n) (fun z ↦ z.1.2 = true) = 0 := by
  exact Soundness.SetsFull.reject_full_log p hp _ (program_invalid p hp invalid) A _ (fun _ h ↦ h)

theorem rpm_accept_off_guard {n : ℕ} (invalid : ¬ Verifier.Sets.validCount (variant p hp) n)
    (B : OracleComp Common.RandomPermutationOracles (Digest × Proof)) :
    Pr{let z ← runAdversaryThen B (Soundness.SetsRom.familyVerifier p hp n)}[z.1.2 = true] = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz accepted
  simp only [runAdversaryThen, mem_support_bind_iff, mem_support_pure_iff] at hz
  obtain ⟨w, _, v, hv, rfl⟩ := hz
  rw [verifier_off_guard p hp invalid, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    support_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  contradiction

end MldsaGkr.Extraction.SetsFull.Scheduled
