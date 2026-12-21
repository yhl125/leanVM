import MldsaGkr.Extraction.SetsBase.Scheduled.Replay
import MldsaGkr.Extraction.SetsBase.Seed

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Profiles (suffixSchedule schedule)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

def startOnI (dg : Digest) (π : Proof) (ℓ : Log) : Option VerifierProgramState :=
  ((Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ) (lookF ℓ)).map (startState π)

theorem extractorReplayI_cut {n : ℕ} (ok : DepthOK (variant p hp) (depth n)) {ℓ₀ ℓ : Log} (hpre : ℓ₀ <+: ℓ)
    {dg : Digest} {π : Proof} {seed : KeccakState} {tr : WhirTrace} {s' : VerifierProgramState}
    (hseed : (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ) (lookF ℓ) = some seed)
    (hrep : replayU (lookF ℓ) (innerProgramCut p hp n dg) (startState π seed) = some ((true,tr),s')) :
    ∃ u t, extractorReplayI p hp (depth n) dg π (lookH ℓ₀) (lookF ℓ₀) = some u ∧ u.roots = s'.roots ∧
      WhirExt.decWhirCutS (suffixSchedule (variant p hp) (depth n)) (u.body.drop (mOff p hp (depth n))) = some t ∧
      TraceAgree (innerKnown p hp (depth n) u.known) t tr := by
  unfold extractorReplayI
  cases h₀ : (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ₀) (lookF ℓ₀) with
  | none =>
    obtain ⟨hR, hsk, hd⟩ := replayU_innerCut_split p hp ok hrep
    obtain ⟨_, hb⟩ := skelBlind_true hsk []
    simp only [startState,List.append_nil] at hb
    obtain ⟨t, ht, ha⟩ := decInner_blankFrom p hp (k := 0) hd
    exact ⟨⟨blankFrom 0 hR,0,s'.roots⟩,t,by simp only [hb,Option.map_some,blankFrom_zero],
      rfl,ht,ha⟩
  | some s =>
    obtain ⟨r,rfl⟩ := hpre
    rw [innerSeed_run_append p hp h₀ r] at hseed
    cases Option.some.inj hseed
    exact replayUpToI_cut p hp (fun x v h => lookF_append_of_some h _) ok hrep

end MldsaGkr.Extraction.SetsBase.Scheduled
