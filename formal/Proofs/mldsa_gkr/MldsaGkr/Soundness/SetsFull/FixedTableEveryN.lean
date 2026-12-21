import MldsaGkr.Soundness.SetsFull.FixedTableInteractive
import MldsaGkr.Soundness.FixedTableEveryN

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

private def toCount {n d : Nat} (ok : validSize n d = true) : Count :=
  ⟨n, ((validSize_iff n d).mp ok).1.1, ((validSize_iff n d).mp ok).1.2⟩

def deployedGoals (n d : Nat) : List (Verifier.Digest → List Ev → Prop) :=
  if ok : validSize n d then fixedGoals p hp (toCount ok) else [fun _ _ => False]

theorem deployed_interactive_sound_every_n (n d : Nat) (x : Verifier.Digest) (σ : Proof.Interactive.Strategy) :
    ∀ G ∈ deployedGoals p hp n d, accBad σ (G x) [] (Verifier.Sets.innerProgram (variant p hp) n d x) ≤
      deployedBound n d (Verifier.rawError (SetsRom.S p hp d)) := by
  by_cases ok : validSize n d = true
  · obtain ⟨_,rfl⟩ := (validSize_iff ..).mp ok
    rw [deployedGoals,dite_eq_left ok,deployedBound,ite_eq_left ok]
    exact fixed_table_interactive p hp (toCount ok) x σ
  · intro G _
    rw [Verifier.Sets.fixed_reject _ ok]
    simp [accBad,deployedBound,ok]

noncomputable def deployedCertFor (n d : Nat) (x : Verifier.Digest) :
    CertG (Verifier.Sets.innerProgram (variant p hp) n d x) (SetsRom.TraceGood p hp n x) := by
  if ok : validSize n d = true then
    obtain ⟨_,rfl⟩ := (validSize_iff ..).mp ok
    exact referenceCert p hp (toCount ok) x
  else
    exact (Spec.dead : Spec _ (fun _ => False)
      (fun b h => b=false ∨ SetsRom.TraceGood p hp n x h) 0 0 0).toCertG

theorem deployed_group_discount_every_n (n d : Nat) (x : Verifier.Digest) (h : List Ev) :
    2⁻¹ ^ min (grindBits h) 64 * (deployedCertFor p hp n d x).ε h ≤
      deployedBound n d (SetsRom.ε p hp n) := by
  by_cases ok : validSize n d = true
  · obtain ⟨_,rfl⟩ := (validSize_iff ..).mp ok
    rw [deployedCertFor,dite_eq_left ok,deployedBound,ite_eq_left ok]
    exact fixed_table_discount p hp (toCount ok) x h
  · simp [deployedCertFor,ok,deployedBound,Spec.toCertG,Spec.certε,Spec.dead]

theorem deployed_rom_full_log_every_n (n d : Nat)
    (A : OracleComp KeccakCalls (Verifier.Digest × Proof)) (QA : Nat) (hA : IsTotalQueryBound A QA) :
    ∀ G ∈ deployedGoals p hp n d,
      SetsRom.PrFullLog A (Proof.Rom.Sets.familyVerifier p hp n d) (deployedEvent p hp n d G) ≤
        deployedBound n d (fullLogBound p hp n QA) := by
  by_cases ok : validSize n d = true
  · obtain ⟨_,rfl⟩ := (validSize_iff ..).mp ok
    rw [deployedGoals,dite_eq_left ok,deployedBound,ite_eq_left ok]
    exact fixed_table_rom_reference p hp (toCount ok) A QA hA
  · intro G _
    rw [Proof.Rom.Sets.familyVerifier,funext (Proof.Rom.Sets.verifierFam_inner p hp n d)]
    exact (reject_full_log p hp _ (Verifier.Sets.fixed_reject _ ok) A _ (fun _ bad => bad.1)).le.trans zero_le

end MldsaGkr.Soundness.SetsFull
