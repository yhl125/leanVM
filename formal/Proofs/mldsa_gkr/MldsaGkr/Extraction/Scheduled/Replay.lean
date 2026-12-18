import MldsaGkr.Extraction.Scheduled.Cut
import MldsaGkr.Extraction.Replay
import MldsaGkr.Proof.Rom.Seeds
import LeanVM.Protocol.EndToEnd.Sound.SkelTargets
import LeanVM.Protocol.EndToEnd.Sound.AgreementExtractor

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

variable {F : KeccakState → Option KeccakState}

def replayUpToI (F : KeccakState → Option KeccakState) (p : ℕ) (s : VerifierProgramState) : Option UpToI :=
  let u := skelReplayUpTo F (skInner p) [] s
  (skelBlind u.2.1 u.2.2.proof u.2.2.roots).map fun b ↦ ⟨u.1 ++ b.1, u.1.length, b.2.2⟩

def innerKnown (p k : ℕ) : ℕ :=
  levelsKnown (16+p) 0 0 (config (generated p)) (k - mOff p)

theorem replayUpToI_spec {F₀ F : KeccakState → Option KeccakState}
    (hF : ∀ x v, F₀ x = some v → F x = some v) {p : ℕ} {s s' : VerifierProgramState} {hR : List Ev}
    (hr : skelReplay F (skInner p) [] s = some (hR, s')) :
    ∃ k, replayUpToI F₀ p s = some ⟨blankFrom k hR, k, s'.roots⟩ ∧ k ≤ hR.length ∧
      k = (skelReplayUpTo F₀ (skInner p) [] s).1.length ∧
      ((skelReplayUpTo F₀ (skInner p) [] s).2.1 = [] → k = hR.length) := by
  set u := skelReplayUpTo F₀ (skInner p) [] s with hu
  obtain ⟨g, hg, hrest⟩ := skelReplayUpTo_prefix hF hr
  rw [← hu] at hg hrest
  obtain ⟨_, hb⟩ := skelBlind_true hrest []
  rw [List.append_nil] at hb
  refine ⟨u.1.length, ?_, by rw [hg, List.length_append]; lia, rfl, fun hn ↦ ?_⟩
  · simp only [replayUpToI, ← hu, hb, Option.map_some, hg, blankFrom_append]
  · rw [hn] at hrest
    simp only [skelReplay, Option.some.injEq, Prod.mk.injEq] at hrest
    rw [hg, ← hrest.1, List.append_nil]

theorem decInner_blankFrom {p k : ℕ} {h : List Ev} {t : WhirTrace}
    (hd : WhirExt.decWhirCutS (generated p) (h.drop (mOff p)) = some t) :
    ∃ t', WhirExt.decWhirCutS (generated p) ((blankFrom k h).drop (mOff p)) = some t' ∧ TraceAgree (innerKnown p k) t' t := by
  rw [blankFrom_drop]
  exact decLevels_blankFrom (16+p) hd

theorem decInner_known {p : ℕ} {h : List Ev} {t : WhirTrace}
    (hd : WhirExt.decWhirCutS (generated p) (h.drop (mOff p)) = some t) : (traceRounds t).length ≤ innerKnown p h.length := by
  simpa only [innerKnown, List.length_drop] using decLevels_known (16+p) (levels := config (generated p)) hd

theorem replayUpToI_cut {F₀ F : KeccakState → Option KeccakState}
    (hF : ∀ x v, F₀ x = some v → F x = some v) {n : ℕ} (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) {d : Digest}
    {s s' : VerifierProgramState} {tr : WhirTrace}
    (hrep : replayU F (innerProgramCut n d) s = some ((true, tr), s')) :
    ∃ u t, replayUpToI F₀ (depth n) s = some u ∧ u.roots = s'.roots ∧
      WhirExt.decWhirCutS (generated (depth n)) (u.body.drop (mOff (depth n))) = some t ∧ TraceAgree (innerKnown (depth n) u.known) t tr := by
  obtain ⟨hR, hsk, hd⟩ := replayU_innerCut_split lo hi hs hrep
  obtain ⟨k, hu, _⟩ := replayUpToI_spec hF hsk
  obtain ⟨t, ht, ha⟩ := decInner_blankFrom (k := k) hd
  exact ⟨_, t, hu, rfl, ht, ha⟩

def extractorReplayI (p : ℕ) (dg : Digest) (π : Proof) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) : Option UpToI :=
  match (Proof.Rom.innerSeed dg).run H F with
  | some seed => replayUpToI F p (startState π seed)
  | none => (skelBlind (skInner p) π []).map fun b ↦ ⟨b.1,0,b.2.2⟩

end MldsaGkr.Extraction.Scheduled
