import MldsaGkr.Soundness.SetsRom.Program
import MldsaGkr.Soundness.SetsRom.Ledger
import MldsaGkr.Proof.Rom.Sets.PrefixCost
import MldsaGkr.Soundness.Queries

namespace MldsaGkr.Soundness.SetsRom
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (count_depth DepthOK)
open MldsaGkr.Verifier (Fits)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec VerifierProgram

variable (p : Params) (hp : Wide p)

abbrev prefixOps := MldsaGkr.Proof.Rom.Sets.prefixOps p hp
abbrev QV := Profiles.calls (variant p hp)

theorem front_fits {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n) (x) :
    Fits (fun _ => True) (prefixOps p hp (depth n)) (front p hp n x) :=
  Verifier.Sets.frontFit (Verifier.Sets.preflight_eq _ ok) x

theorem opening_unit (d : Nat) (cs : List StackClaim) :
    (openingG p hp d cs).bind (fun _ => ret ()) =
      Profiles.openingFor 17 (Profiles.schedule (variant p hp) d) cs := by
  delta openingG Verifier.Sets.openingG Profiles.openingFor
  generalize variant p hp = v
  simp only [VerifierProgram.bind_eq,VerifierProgram.bind_assoc,Whir.Sound.whirLevelsG_unit]

theorem program_plain {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n) (x) :
    program p hp n x = (front p hp n x).bind fun cs =>
      (Profiles.openingFor 17 (Profiles.schedule (variant p hp) (depth n)) cs).bind fun _ => ret true := by
  delta program Verifier.Sets.program Verifier.Sets.dispatch
  rw [Verifier.Sets.preflight_eq _ ok]
  rfl

theorem plain_cost {d : Nat} (ok : DepthOK (variant p hp) d) (cs) :
    let s := Profiles.schedule (variant p hp) d
    Costs (d+12) (Profiles.openingFor 17 s cs) (4+whirCost (d+12) (17+d) (config s)) (fun _ => True) := by
  obtain ⟨_,_,_,_,_,_,_,hh,hq,_⟩ := Profiles.geometry (variant p hp) ok.1 (depth_le ok)
  intro s
  delta Profiles.openingFor
  apply Costs.seq (Costs.require (n := 0) _) _ (by omega)
  intro u _
  apply Costs.seq Costs.sampleE _ (by omega)
  intro y _
  rw [Nat.sub_zero,Nat.add_sub_cancel_left]
  exact costs_whirLevels (height := d+12) (17+d) _ _ _ 0 ⟨_,[],[]⟩ (17+d) rfl hh hq

noncomputable def familyVerifier (n : Nat) (z : Verifier.Digest × Proof) :=
  verifierComp (MldsaGkr.Proof.Rom.Sets.innerSeed p hp z.1) (program p hp n z.1) z.2

theorem queryBound {n : Nat} (ok : Verifier.Sets.validCount (variant p hp) n) (z : Verifier.Digest × Proof) :
    IsTotalQueryBound (familyVerifier p hp n z) (QV p hp (depth n)) := by
  apply IsTotalQueryBound.mono _ (Nat.le_max_right _ _)
  delta familyVerifier verifierComp LeanVM.Protocol.Compile.Rom.verify Profiles.proofCost
  rw [Nat.add_assoc]
  refine isTotalQueryBound_bind (isTotalQueryBound_seedRun (MldsaGkr.Proof.Rom.Sets.innerSeed p hp z.1))
    fun st => ?_
  delta runProofWithHash
  rw [program_plain p hp ok, ←Nat.add_zero (MldsaGkr.Proof.Rom.duplexCost _ _ _ + _)]
  refine isTotalQueryBound_bind (MldsaGkr.Proof.Rom.Sets.prefix_bound p hp ok z.1 _ _
    _ (by simp) (by simp) ?_) fun o => ?_
  · intro cs s' hk hh
    have h := (plain_cost p hp ((count_depth _ _).mp ok).2 cs).bind (m := 0)
      (f := fun _ => ret true) (R := fun _ => True) (fun _ _ => trivial)
    exact (isTotalQueryBound_run _ _ s' _ _ h hh hk).mono (by omega)
  · rcases o with _ | ⟨_ | _, _⟩ <;> trivial

end MldsaGkr.Soundness.SetsRom
