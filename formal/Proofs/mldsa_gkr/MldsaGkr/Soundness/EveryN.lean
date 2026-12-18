import MldsaGkr.Soundness.Interactive
import MldsaGkr.Soundness.Signatures

/-!
This module establishes `interactive_sound_every_n`, `group_discount_every_n`, `rom_full_log_every_n` for the batch verifier.
-/

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Bridge.StatementTree (Record)
open MldsaGkr.Verifier (rawError)
open MldsaGkr.Proof.Interactive (accBad)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open LeanVM.Protocol.EndToEnd.Sound OracleComp OracleSpec
open scoped ENNReal

noncomputable def fullLogBound (s : Schedule p) (QA : Nat) : ℝ≥0∞ :=
  let T := QA + QV s
  T * (ε s s.ℓ₀ + 5*T / 2^256)

abbrev Witness (n : Nat) := MldsaGkr.Bridge.Records.Stack (2 ^ depth n)

theorem interactive_sound_every_n (n : Nat) (hn : 1 ≤ n) (d : Digest256) (σ : MldsaGkr.Proof.Interactive.Strategy) :
    let s := scheduleFor n
    ∀ G ∈ [TraceGood n s d, GoodCand n s d],
      accBad σ G [] (program n s d) ≤ tagBound n (rawError (S s s.ℓ₀)) := by
  dsimp only
  by_cases tag : 40 + depth n ≤ 64
  · rw [schedule_on_tag hn tag, tagBound, ite_eq_left tag]
    exact interactive_sound n hn (header_of_tag tag) _ (profile n hn tag).property d σ
  · intro G _
    rw [program_off_tag tag]
    simp [accBad, tagBound, tag]

theorem group_discount_every_n (n : Nat) (hn : 1 ≤ n) (d : Digest256) (h : List Ev) :
    let s := scheduleFor n
    2⁻¹ ^ min (grindBits h) 64 * (cert n s d).ε h ≤ tagBound n (ε s s.ℓ₀) := by
  dsimp only
  by_cases tag : 40 + depth n ≤ 64
  · rw [schedule_on_tag hn tag, tagBound, ite_eq_left tag]
    exact group_discount n hn (header_of_tag tag) _ (profile n hn tag).property d h
  · have invalid : ¬ (Hdr n (depth n) ∧ Checked (depth n) (scheduleFor n)) := by
      simp [scheduleFor, tag, Checked, check, geometry]
    refine le_trans (mul_le_mul_right (cert_le h) _) ?_
    simp [Spec.certε, closedSpec, invalid, Spec.dead, tagBound, tag]

/-- A rejecting program cannot accept on any outcome in the support of the full log. -/
theorem reject_full_log {n : Nat} (P : Digest256 → VerifierProgram Bool)
    (reject : ∀ d, P d = .fail) (A : OracleComp KeccakCalls (Digest256 × Proof))
    (event : (((Digest256 × Proof) × Bool) × Log) → Prop) (accept : ∀ z, event z → z.1.2 = true) :
    PrFullLog A (fun z => verifierComp ((MldsaGkr.Proof.Rom.innerSeeds n (depth n)).seed z.1) (P z.1) z.2) event = 0 := by
  apply prEvent_eq_zero_of_forall_mem_support
  intro z hz bad
  have family : verifierFam (MldsaGkr.Proof.Rom.innerSeeds n (depth n)) (MldsaGkr.Verifier.guardedFamily P) =
      fun z => verifierComp ((MldsaGkr.Proof.Rom.innerSeeds n (depth n)).seed z.1) (P z.1) z.2 := by
    funext z
    simp only [verifierFam, MldsaGkr.Proof.Rom.innerSeeds, family_node]
  rw [← family] at hz
  have ok := verifyFam_of_mem_support_logExperiment A hz (accept z bad)
  simp only [MldsaGkr.Proof.Rom.innerSeeds, family_node, reject] at ok
  obtain ⟨_, _, _, run⟩ := xrun_of_verify ok
  simp [xrun] at run

theorem rom_full_log_every_n (n : Nat) (hn : 1 ≤ n)
    (A : OracleComp KeccakCalls (Digest256 × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    let s := scheduleFor n
    ∀ G ∈ [TraceGood n s, GoodCand n s],
      PrFullLog A (familyVerifier n s) (acceptAndBadAt n s G) ≤ tagBound n (fullLogBound s QA) := by
  dsimp only
  by_cases tag : 40 + depth n ≤ 64
  · rw [schedule_on_tag hn tag, tagBound, ite_eq_left tag]
    exact rom_full_log n hn (header_of_tag tag) _ (profile n hn tag).property A QA hA
  · intro G _
    exact (reject_full_log (n := n) _ (program_off_tag tag _) A _ (fun _ bad => bad.1)).le.trans
      zero_le

end MldsaGkr
