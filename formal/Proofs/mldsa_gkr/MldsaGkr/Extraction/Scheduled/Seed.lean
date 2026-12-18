import MldsaGkr.Extraction.Scheduled.Replay
import MldsaGkr.Extraction.Seed

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

def startOnI (dg : Digest) (π : Proof) (ℓ : Log) : Option VerifierProgramState :=
  ((Proof.Rom.innerSeed dg).run (lookH ℓ) (lookF ℓ)).map (startState π)

theorem extractorReplayI_cut {n : ℕ} (lo : 4 ≤ depth n) (hi : depth n ≤ 24)
    (hs : Checked (depth n) (generated (depth n))) {ℓ₀ ℓ : Log} (hpre : ℓ₀ <+: ℓ)
    {dg : Digest} {π : Proof} {seed : KeccakState} {tr : WhirTrace} {s' : VerifierProgramState}
    (hseed : (Proof.Rom.innerSeed dg).run (lookH ℓ) (lookF ℓ) = some seed)
    (hrep : replayU (lookF ℓ) (innerProgramCut n dg) (startState π seed) = some ((true,tr),s')) :
    ∃ u t, extractorReplayI (depth n) dg π (lookH ℓ₀) (lookF ℓ₀) = some u ∧ u.roots = s'.roots ∧
      WhirExt.decWhirCutS (generated (depth n)) (u.body.drop (mOff (depth n))) = some t ∧
      TraceAgree (innerKnown (depth n) u.known) t tr := by
  unfold extractorReplayI
  cases h₀ : (Proof.Rom.innerSeed dg).run (lookH ℓ₀) (lookF ℓ₀) with
  | none =>
    obtain ⟨hR, hsk, hd⟩ := replayU_innerCut_split lo hi hs hrep
    obtain ⟨_, hb⟩ := skelBlind_true hsk []
    simp only [startState,List.append_nil] at hb
    obtain ⟨t, ht, ha⟩ := decInner_blankFrom (k := 0) hd
    exact ⟨⟨blankFrom 0 hR,0,s'.roots⟩,t,by simp only [hb,Option.map_some,blankFrom_zero],
      rfl,ht,ha⟩
  | some s =>
    obtain ⟨r,rfl⟩ := hpre
    rw [innerSeed_run_append h₀ r] at hseed
    cases Option.some.inj hseed
    exact replayUpToI_cut (fun x v h => lookF_append_of_some h _) lo hi hs hrep

end MldsaGkr.Extraction.Scheduled
