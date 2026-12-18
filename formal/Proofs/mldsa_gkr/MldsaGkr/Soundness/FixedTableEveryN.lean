import MldsaGkr.Soundness.EveryN
import MldsaGkr.Soundness.FixedTableInteractive

/-! Interactive and random-oracle soundness for the fixed-table verifier at each batch size. -/

namespace MldsaGkr
open MldsaGkr.Bridge.StatementTree (Count Record)
open MldsaGkr.Verifier (innerProgram innerGoodRun goodCand rawError)
open MldsaGkr.Proof.Interactive (accBad)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open OracleComp OracleSpec
open scoped ENNReal

private def countOfValid {n p} (ok : validSize n p = true) : Count :=
  ⟨n, ((validSize_iff n p).mp ok).1.1, ((validSize_iff n p).mp ok).1.2⟩

theorem fixed_table_reject {n p} (invalid : validSize n p ≠ true) (d) :
    innerProgram n p d = .fail := by
  simp only [innerProgram, MldsaGkr.Verifier.frontClaims, invalid, VerifierProgram.require, Bool.false_eq_true, ite_false,
    VerifierProgram.bind_eq, VerifierProgram.bind]

/-- Both reference goals on a valid input. On rejection even accepting with goal False costs zero. -/
noncomputable def deployedGoals (n p : Nat) : List (Digest256 → List Ev → Prop) :=
  if ok : validSize n p then [innerGoodRun (countOfValid ok) p, goodCand (countOfValid ok)]
  else [fun _ _ => False]

theorem deployed_interactive_sound_every_n (n : Nat) (hn : 1 ≤ n) (p : Nat) (d : Digest256) (σ : MldsaGkr.Proof.Interactive.Strategy) :
    let s := generated p
    ∀ G ∈ deployedGoals n p,
      accBad σ (G d) [] (innerProgram n p d) ≤ deployedBound n p (rawError (S s s.ℓ₀)) := by
  dsimp only
  by_cases ok : validSize n p = true
  · obtain ⟨⟨_, hi⟩, rfl⟩ := (validSize_iff n p).mp ok
    let c : Count := ⟨n, hn, hi⟩
    intro G mem
    simp only [deployedGoals, dite_eq_left ok, List.mem_cons, List.not_mem_nil, or_false] at mem
    rw [deployedBound, ite_eq_left ok]
    rcases mem with rfl | rfl
    · exact fixed_table_interactive c d σ (innerGoodRun c c.depth) List.mem_cons_self
    · exact fixed_table_interactive c d σ (goodCand c) (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro G _
    rw [fixed_table_reject ok]
    simp [accBad, deployedBound, ok]

private noncomputable def failCert (G : List Ev → Prop) : CertG .fail G :=
  (Spec.fail : Spec .fail (fun _ => False) (fun b h => b = false ∨ G h) 0 0 0).toCertG

/-- The schedule-specific certificate on the fixed-table branch and the certificate of the failure instruction otherwise. -/
noncomputable def deployedCertFor (n p : Nat) (d : Digest256) :
    CertG (innerProgram n p d) (TraceGood n (generated (depth n)) d) := by
  if ok : validSize n p = true then
    obtain ⟨_, rfl⟩ := (validSize_iff n p).mp ok
    exact referenceCert (countOfValid ok) d
  else
    exact (fixed_table_reject ok d).symm ▸ failCert _

theorem deployed_group_discount_every_n (n : Nat) (hn : 1 ≤ n) (p : Nat) (d : Digest256) (h : List Ev) :
    let s := generated p
    2⁻¹ ^ min (grindBits h) 64 * (deployedCertFor n p d).ε h ≤ deployedBound n p (ε s s.ℓ₀) := by
  dsimp only
  by_cases ok : validSize n p = true
  · obtain ⟨⟨_, hi⟩, rfl⟩ := (validSize_iff n p).mp ok
    rw [deployedCertFor, dite_eq_left ok, deployedBound, ite_eq_left ok]
    exact fixed_table_discount ⟨n, hn, hi⟩ d h
  · simp only [deployedCertFor, dite_eq_right ok, deployedBound, ite_eq_right ok]
    rw [cert_error_cast]
    simp [failCert, Spec.toCertG, Spec.certε, Spec.fail]

theorem deployed_rom_full_log_every_n (n : Nat) (hn : 1 ≤ n) (p : Nat)
    (A : OracleComp KeccakCalls (Digest256 × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    ∀ G ∈ deployedGoals n p,
      PrFullLog A (MldsaGkr.Proof.Rom.familyVerifier n p) (deployedEvent n p G) ≤
        deployedBound n p (fullLogBound (generated p) QA) := by
  by_cases ok : validSize n p = true
  · obtain ⟨⟨_, hi⟩, rfl⟩ := (validSize_iff n p).mp ok
    intro G mem
    rw [deployedGoals, dite_eq_left ok] at mem
    rw [deployedBound, ite_eq_left ok]
    exact fixed_table_rom_reference ⟨n, hn, hi⟩ A QA hA G mem
  · intro G _
    have fam := funext (MldsaGkr.Proof.Rom.verifierFam_inner n p)
    rw [show MldsaGkr.Proof.Rom.familyVerifier n p = _ from fam]
    exact (reject_full_log (n := n) _ (fixed_table_reject ok) A _ (fun _ bad => bad.1)).le.trans
      zero_le

end MldsaGkr
