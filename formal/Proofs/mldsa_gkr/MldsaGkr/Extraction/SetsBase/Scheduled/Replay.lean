import MldsaGkr.Extraction.SetsBase.Scheduled.Cut
import MldsaGkr.Extraction.SetsBase.Replay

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

variable (p : Params) (hp : Wide p)

def replayUpToI (F : KeccakState → Option KeccakState) (j : ℕ) (s : VerifierProgramState) : Option UpToI :=
  let u := skelReplayUpTo F (skInner p hp j) [] s
  (skelBlind u.2.1 u.2.2.proof u.2.2.roots).map fun b ↦ ⟨u.1 ++ b.1, u.1.length, b.2.2⟩

def innerKnown (j k : ℕ) : ℕ :=
  levelsKnown (16+(j+1)) 0 0 (config (suffixSchedule (variant p hp) j)) (k - mOff p hp j)

theorem replayUpToI_spec {F₀ F : KeccakState → Option KeccakState}
    (hF : ∀ x v, F₀ x = some v → F x = some v) {j : ℕ} {s s' : VerifierProgramState} {hR : List Ev}
    (hr : skelReplay F (skInner p hp j) [] s = some (hR, s')) :
    ∃ k, replayUpToI p hp F₀ j s = some ⟨blankFrom k hR, k, s'.roots⟩ ∧ k ≤ hR.length ∧
      k = (skelReplayUpTo F₀ (skInner p hp j) [] s).1.length ∧
      ((skelReplayUpTo F₀ (skInner p hp j) [] s).2.1 = [] → k = hR.length) := by
  set u := skelReplayUpTo F₀ (skInner p hp j) [] s with hu
  obtain ⟨g, hg, hrest⟩ := skelReplayUpTo_prefix hF hr
  rw [← hu] at hg hrest
  obtain ⟨_, hb⟩ := skelBlind_true hrest []
  rw [List.append_nil] at hb
  refine ⟨u.1.length, ?_, by rw [hg, List.length_append]; lia, rfl, fun hn ↦ ?_⟩
  · simp only [replayUpToI, ← hu, hb, Option.map_some, hg, blankFrom_append]
  · rw [hn] at hrest
    simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hrest
    rw [hg, ← hrest.1, List.append_nil]

theorem decInner_blankFrom {j k : ℕ} {h : List Ev} {t : WhirTrace}
    (hd : WhirExt.decWhirCutS (suffixSchedule (variant p hp) j) (h.drop (mOff p hp j)) = some t) :
    ∃ t', WhirExt.decWhirCutS (suffixSchedule (variant p hp) j) ((blankFrom k h).drop (mOff p hp j)) = some t' ∧ TraceAgree (innerKnown p hp j k) t' t := by
  rw [blankFrom_drop]
  exact decLevels_blankFrom (16+(j+1)) hd

theorem decInner_known {j : ℕ} {h : List Ev} {t : WhirTrace}
    (hd : WhirExt.decWhirCutS (suffixSchedule (variant p hp) j) (h.drop (mOff p hp j)) = some t) : (traceRounds t).length ≤ innerKnown p hp j h.length := by
  simpa only [innerKnown, List.length_drop] using decLevels_known (16+(j+1)) (levels := config (suffixSchedule (variant p hp) j)) hd

theorem replayUpToI_cut {F₀ F : KeccakState → Option KeccakState}
    (hF : ∀ x v, F₀ x = some v → F x = some v) {n : ℕ} (ok : DepthOK (variant p hp) (depth n)) {d : Digest}
    {s s' : VerifierProgramState} {tr : WhirTrace}
    (hrep : replayU F (innerProgramCut p hp n d) s = some ((true, tr), s')) :
    ∃ u t, replayUpToI p hp F₀ (depth n) s = some u ∧ u.roots = s'.roots ∧
      WhirExt.decWhirCutS (suffixSchedule (variant p hp) (depth n)) (u.body.drop (mOff p hp (depth n))) = some t ∧ TraceAgree (innerKnown p hp (depth n) u.known) t tr := by
  obtain ⟨hR, hsk, hd⟩ := replayU_innerCut_split p hp ok hrep
  obtain ⟨k, hu, _⟩ := replayUpToI_spec p hp hF hsk
  obtain ⟨t, ht, ha⟩ := decInner_blankFrom p hp (k := k) hd
  exact ⟨_, t, hu, rfl, ht, ha⟩

def extractorReplayI (j : ℕ) (dg : Digest) (π : Proof) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) : Option UpToI :=
  match (Proof.Rom.Sets.innerSeed p hp dg).run H F with
  | some seed => replayUpToI p hp F j (startState π seed)
  | none => (skelBlind (skInner p hp j) π []).map fun b ↦ ⟨b.1,0,b.2.2⟩

end MldsaGkr.Extraction.SetsBase.Scheduled
