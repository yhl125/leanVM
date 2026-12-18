import MldsaGkr.Verifier.Family
import MldsaGkr.Soundness.Family
import MldsaGkr.Soundness.History
import MldsaGkr.Soundness.Queries

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

/-- Erasing the WHIR trace gives the byte verifier used for replay. -/
theorem program_eq_verifier (n : Nat) (s : Schedule (depth n)) :
    program n s = MldsaGkr.Verifier.program n s := by
  funext d
  rw [program_plain]
  simp only [front, MldsaGkr.Verifier.program, VerifierProgram.bind_eq,
    VerifierProgram.pure_eq, VerifierProgram.bind_assoc]

noncomputable abbrev PrFullLog (A : OracleComp KeccakCalls (Verifier.Digest × Proof))
    (V : Verifier.Digest × Proof → OracleComp KeccakCalls Bool)
    (event : (((Verifier.Digest × Proof) × Bool) × Log) → Prop) :=
  Pr{let z ← logExperiment A V}[event z]

noncomputable def replayHistory (n : Nat) (s : Schedule (depth n)) (z : Verifier.Digest × Proof) (l : Log) :=
  extractedHistory (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1) (program n s z.1) z.2

noncomputable def acceptAndBadAt (n : Nat) (s : Schedule (depth n))
    (G : Verifier.Digest → List Ev → Prop) (z : (((Verifier.Digest × Proof) × Bool) × Log)) :=
  z.1.2 = true ∧ (Fail (MldsaGkr.Proof.Rom.innerSeeds n (depth n)) z.2 ∨
    Compile.Rom.verify (lookH z.2) (lookF z.2) (MldsaGkr.Proof.Rom.innerSeed z.1.1.1)
      (program n s z.1.1.1) z.1.1.2 ≠ some true ∨ ¬ G z.1.1.1 (replayHistory n s z.1.1 z.2))

theorem rom_of_certificate (n : Nat) (s : Schedule (depth n)) (hs : Checked (depth n) s)
    (G : Verifier.Digest → List Ev → Prop) (C : ∀ d, CertG (program n s d) (G d))
    (init : ∀ d, (C d).D []) (e : ℝ≥0∞)
    (bound : ∀ d h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (C d).ε h ≤ e)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    PrFullLog A (familyVerifier n s) (acceptAndBadAt n s G) ≤
      (QA + QV s : Nat) * (e + ((5*(QA+QV s) : Nat) : ℝ≥0∞) / 2^256) := by
  let P := program n s
  let seeds := MldsaGkr.Proof.Rom.innerSeeds n (depth n)
  have family : verifierFam seeds (guardedFamily P) = familyVerifier n s := by
    funext z
    simp only [verifierFam,seeds,MldsaGkr.Proof.Rom.innerSeeds,family_node]
    rfl
  unfold PrFullLog acceptAndBadAt
  rw [←family]
  refine le_trans (b := ((QA+QV s : Nat) : ℝ≥0∞) * e + failBound seeds (QA + QV s)) ?_ ?_
  rotate_left
  ·
    rw [failBound_of_offs_nil (σ := seeds) rfl,mul_add _ e]
    apply add_le_add le_rfl
    rw [show (2:ℝ≥0∞)^256 = 2 * 2^255 by rw [pow_succ,mul_comm],← mul_div_assoc,
      ← Nat.cast_mul,← ENNReal.mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
    apply ENNReal.div_le_div_right
    rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by simp, ← Nat.cast_mul]
    apply Nat.cast_le.mpr
    generalize QA + QV s = t
    rcases t with _|t
    · norm_num
    · nlinarith
  refine romSound_logG (guardedFamily P) (familyCert C) seeds (family_root P) (by
      rw [show P = MldsaGkr.Verifier.program n s from program_eq_verifier n s]
      exact MldsaGkr.Verifier.digestProgram_rowsFit n s) e
    (family_discount C bound) A QA hA _ (fun z => family ▸ queryBound n s hs z)
    (fun z l => Fail seeds l ∨ Compile.Rom.verify (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1)
      (P z.1) z.2 ≠ some true ∨ ¬ G z.1 (replayHistory n s z l)) ?_
  intro z l hf hv bad
  change Compile.Rom.verify _ _ (MldsaGkr.Proof.Rom.innerSeed z.1) (nodeAt _ (innerRoot z.1)) _ = _ at hv
  rw [family_node] at hv
  rcases bad with fail | reject | wrong
  · exact (hf fail).elim
  · exact (reject hv).elim
  constructor
  · refine ⟨innerRoot z.1, ?_, le_rfl, (family_root P z.1).2.1, ?_⟩
    · change innerRoot z.1 <+: extractedFrom (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1)
        (nodeAt _ (innerRoot z.1)) (innerRoot z.1) z.2
      rw [family_node,extractedFrom_eq _ _ _ _ _ _ hv]
      exact List.prefix_append ..
    · change anyD C (innerRoot z.1)
      simpa only [List.append_nil] using (anyD_iff C z.1 []).mpr (init _)
  · rintro ⟨d,h,he,ok⟩
    change extractedFrom (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1)
      (nodeAt _ (innerRoot z.1)) (innerRoot z.1) _ = innerRoot d ++ h at he
    rw [family_node,extractedFrom_eq _ _ _ _ _ _ hv] at he
    have de := innerRoot_eq_of_prefix ⟨_,he.symm⟩ (List.prefix_append _ _)
    subst d
    apply wrong
    change G _ (extractedHistory (lookH l) (lookF l) (MldsaGkr.Proof.Rom.innerSeed z.1) (P z.1) z.2)
    rwa [List.append_cancel_left he]

end MldsaGkr
