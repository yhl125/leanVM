import MldsaGkr.Soundness.SetsFull.Interactive
import MldsaGkr.Soundness.SetsFull.Signatures
import MldsaGkr.Soundness.EveryN

namespace MldsaGkr.Soundness.SetsFull
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Bridge.StatementTree (Count)
open Proof.Interactive (accBad)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound OracleComp OracleSpec
open scoped ENNReal
variable (p : Params) (hp : Wide p)

noncomputable def tagBound (n : Nat) (e : ℝ≥0∞) :=
  if Verifier.Sets.validCount (variant p hp) n then e else 0

theorem program_invalid {n : Nat} (bad : ¬ Verifier.Sets.validCount (variant p hp) n) (x) :
    SetsRom.program p hp n x = .fail :=
  SetsRom.program_off_tag p hp (by delta Verifier.Sets.validCount at bad; omega) x

theorem interactive_sound_every_n (n : Nat) (x : Verifier.Digest) (σ : Proof.Interactive.Strategy) :
    ∀ G ∈ [SetsRom.TraceGood p hp n x, SetsRom.GoodCand p hp n x],
      accBad σ G [] (SetsRom.program p hp n x) ≤ tagBound p hp n (Verifier.rawError (SetsRom.S p hp (depth n))) := by
  by_cases ok : Verifier.Sets.validCount (variant p hp) n
  · rw [tagBound,ite_eq_left ok]
    exact interactive_sound p hp ok x σ
  · intro G _
    rw [program_invalid p hp ok]
    simp [accBad,tagBound,ok]

theorem group_discount_every_n (n : Nat) (x : Verifier.Digest) (h : List Ev) :
    2⁻¹ ^ min (grindBits h) 64 * (cert p hp n x).ε h ≤ tagBound p hp n (SetsRom.ε p hp n) := by
  by_cases ok : Verifier.Sets.validCount (variant p hp) n
  · rw [tagBound,ite_eq_left ok]
    exact group_discount p hp ok x h
  · simp [cert,tagBound,ok,Spec.toCertG,Spec.certε,Spec.dead]

theorem sharp_margin_every_n (n : Nat) :
    tagBound p hp n (SetsRom.ε p hp n) ≤ 2⁻¹ ^ 128 := by
  delta tagBound
  split
  next ok => exact SetsRom.sharp_margin_every_n p hp ok
  next => exact zero_le

theorem reject_full_log (P : Verifier.Digest → VerifierProgram Bool)
    (reject : ∀ x, P x = .fail) (A : OracleComp KeccakCalls (Verifier.Digest × Proof))
    (event : (((Verifier.Digest × Proof) × Bool) × Log) → Prop) (accept : ∀ z, event z → z.1.2 = true) :
    SetsRom.PrFullLog A (fun z => verifierComp (Proof.Rom.Sets.innerSeed p hp z.1) (P z.1) z.2) event = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz bad
  have family : verifierFam (Proof.Rom.Sets.innerSeeds p hp 1 4) (Verifier.guardedFamily P) =
      fun z => verifierComp (Proof.Rom.Sets.innerSeed p hp z.1) (P z.1) z.2 := by
    funext z
    simp only [verifierFam, Proof.Rom.Sets.innerSeeds, family_node]
  rw [← family] at hz
  have ok := verifyFam_of_mem_support_logExperiment A hz (accept z bad)
  simp only [Proof.Rom.Sets.innerSeeds, family_node, reject] at ok
  obtain ⟨_, _, _, run⟩ := xrun_of_verify ok
  simp [xrun] at run

theorem rom_full_log_every_n (n : Nat)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    ∀ G ∈ [SetsRom.TraceGood p hp n, SetsRom.GoodCand p hp n],
      SetsRom.PrFullLog A (SetsRom.familyVerifier p hp n) (SetsRom.acceptAndBadAt p hp n G) ≤
        tagBound p hp n (fullLogBound p hp n QA) := by
  by_cases ok : Verifier.Sets.validCount (variant p hp) n
  · rw [tagBound,ite_eq_left ok]
    exact rom_full_log p hp ok A QA hA
  · intro G _
    exact (reject_full_log p hp _ (program_invalid p hp ok) A _ (fun _ bad => bad.1)).le.trans zero_le

end MldsaGkr.Soundness.SetsFull
