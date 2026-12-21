import MldsaGkr.Proof.Rom.Sets.Queries
import MldsaGkr.Soundness.SetsRom.Family
import MldsaGkr.Soundness.SetsRom.History
import MldsaGkr.Soundness.Rom

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Proof.Rom.Sets (innerSeeds innerSeed)
open MldsaGkr.Verifier (innerRoot innerRoot_eq_of_prefix guardedFamily)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

noncomputable abbrev PrFullLog := MldsaGkr.PrFullLog

variable (p : Params) (hp : Wide p)

noncomputable abbrev replay (n : Nat) (z : Verifier.Digest × Proof) (l : Log) :=
  Compile.Rom.verify (lookH l) (lookF l) (innerSeed p hp z.1) (program p hp n z.1) z.2

noncomputable abbrev history (n : Nat) (z : Verifier.Digest × Proof) (l : Log) :=
  extractedHistory (lookH l) (lookF l) (innerSeed p hp z.1) (program p hp n z.1) z.2

noncomputable abbrev replayHistory := history p hp

theorem verifierFam_program {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n) :
    verifierFam (innerSeeds p hp n (depth n)) (Verifier.Sets.digestProgram (variant p hp) n) =
      familyVerifier p hp n := by
  rw [digest_family p hp ok]
  funext z
  simp only [verifierFam,innerSeeds,family_node]
  rfl

theorem fixed_replay {n d : Nat} (ok : validSize n d = true) (z l) :
    replay p hp n z l = MldsaGkr.Proof.Rom.Sets.replay p hp n d z l ∧
    history p hp n z l = MldsaGkr.Proof.Rom.Sets.history p hp n d z l := by
  delta replay history
  rw [fixed_table_program p hp ok]
  exact ⟨rfl,rfl⟩

noncomputable def acceptAndBadAt (n : Nat) (G : Verifier.Digest → List Ev → Prop)
    (z : (((Verifier.Digest × Proof) × Bool) × Log)) :=
  z.1.2 = true ∧ (Fail (innerSeeds p hp n (depth n)) z.2 ∨
    replay p hp n z.1.1 z.2 ≠ some true ∨ ¬ G z.1.1.1 (history p hp n z.1.1 z.2))

private theorem full_bound (σ : Seeds Verifier.Digest) (offs : σ.offs = []) (t : Nat) (e : ℝ≥0∞) :
    t * e + failBound σ t ≤ t * (e + ((5*t : Nat) : ℝ≥0∞) / 2^256) := by
  rw [failBound_of_offs_nil (σ := σ) offs,mul_add _ e]
  apply add_le_add le_rfl
  rw [show (2:ℝ≥0∞)^256 = 2 * 2^255 by rw [pow_succ,mul_comm],← mul_div_assoc,
    ← Nat.cast_mul,← ENNReal.mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top]
  apply ENNReal.div_le_div_right
  rw [show (2 : ℝ≥0∞) = ((2 : ℕ) : ℝ≥0∞) by simp, ← Nat.cast_mul]
  apply Nat.cast_le.mpr
  rcases t with _|t
  · norm_num
  · nlinarith

/-- Lift a certificate for each digest to the complete logged experiment. -/
theorem rom_of_certificate {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n)
    (G : Verifier.Digest → List Ev → Prop) (C : ∀ x, CertG (program p hp n x) (G x))
    (init : ∀ x, (C x).D []) (e : ℝ≥0∞)
    (bound : ∀ x h, (2 : ℝ≥0∞)⁻¹ ^ min (grindBits h) 64 * (C x).ε h ≤ e)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    PrFullLog A (familyVerifier p hp n) (acceptAndBadAt p hp n G) ≤
      (QA + QV p hp (depth n) : Nat) * (e + ((5*(QA+QV p hp (depth n)) : Nat) : ℝ≥0∞) / 2^256) := by
  let P := program p hp n
  let seeds := innerSeeds p hp n (depth n)
  have family : verifierFam seeds (guardedFamily P) = familyVerifier p hp n := by
    rw [← digest_family p hp ok]
    exact verifierFam_program p hp ok
  delta PrFullLog MldsaGkr.PrFullLog acceptAndBadAt
  rw [←family]
  refine le_trans ?_ (full_bound seeds rfl _ _)
  refine romSound_logG (guardedFamily P) (familyCert p hp C) seeds (family_root p hp n)
    (family_rows p hp ok) e (family_discount p hp C bound) A QA hA _
    (fun z => family ▸ queryBound p hp ok z)
    (fun z l => Fail seeds l ∨ replay p hp n z l ≠ some true ∨ ¬ G z.1 (history p hp n z l)) ?_
  intro z l hf hv bad
  change Compile.Rom.verify _ _ (innerSeed p hp z.1) (nodeAt _ (innerRoot z.1)) _ = _ at hv
  rw [MldsaGkr.family_node] at hv
  rcases bad with fail | reject | wrong
  · exact (hf fail).elim
  · exact (reject hv).elim
  constructor
  · refine ⟨innerRoot z.1, ?_, le_rfl, (family_root p hp n z.1).2.1, ?_⟩
    · change innerRoot z.1 <+: extractedFrom (lookH l) (lookF l) (innerSeed p hp z.1)
        (nodeAt _ (innerRoot z.1)) (innerRoot z.1) z.2
      rw [MldsaGkr.family_node,extractedFrom_eq _ _ _ _ _ _ hv]
      exact List.prefix_append ..
    · change anyD C (innerRoot z.1)
      simpa only [List.append_nil] using (anyD_iff p hp C z.1 []).mpr (init _)
  · rintro ⟨x,h,he,good⟩
    change extractedFrom (lookH l) (lookF l) (innerSeed p hp z.1)
      (nodeAt _ (innerRoot z.1)) (innerRoot z.1) _ = innerRoot x ++ h at he
    rw [MldsaGkr.family_node,extractedFrom_eq _ _ _ _ _ _ hv] at he
    have de := innerRoot_eq_of_prefix ⟨_,he.symm⟩ (List.prefix_append _ _)
    subst x
    apply wrong
    change G _ (extractedHistory (lookH l) (lookF l) (innerSeed p hp z.1) (P z.1) z.2)
    rwa [List.append_cancel_left he]

end MldsaGkr.Soundness.SetsRom
