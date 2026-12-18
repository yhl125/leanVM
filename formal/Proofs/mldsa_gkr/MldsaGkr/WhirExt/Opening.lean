import MldsaGkr.Soundness.Whir
import LeanVM.Protocol.EndToEnd.Sound.NoBadProb

namespace MldsaGkr.WhirExt

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Sound LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Params

variable {p : ℕ}

def verifyStackedOpeningCutS (s : Schedule p) (claims : List StackClaim) : VerifierProgram WhirTrace :=
  (VerifierProgram.require (StackedOk claims)).bind fun _ ↦ VerifierProgram.sampleChallenge.bind fun c ↦
    whirLevelsGF (16+p) (finCut (16+p)) 0 (config s) ⟨dot (powers c claims.length) (claims.map (·.2)), [], []⟩

def skWhirS (s : Schedule p) := skLevels (16+p) 0 0 (config s)

def decWhirCutS (s : Schedule p) := decLevels (16+p) 0 0 (config s)

theorem xcut_verifyStackedOpeningG {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}
    (s : Schedule p) (claims : List StackClaim) :
    XCut H F (openingG s claims) (verifyStackedOpeningCutS s claims) := by
  refine XCut.bind _ fun _ _ ↦ XCut.bind _ fun c _ ↦ ?_
  rw [whirLevelsG_eq]
  exact xcut_whirLevelsGF _ _ _ _ _ _

theorem rows_verifyStackedOpeningCut (s : Schedule p) (claims : List StackClaim) :
    Rows (fun _ ↦ True) (verifyStackedOpeningCutS s claims) :=
  Rows.bind (Moves.require _).rows fun _ _ ↦
    Rows.bind Moves.sampleE.rows fun _ _ ↦ rows_whirLevelsCut _ _ _ _

theorem skel_verifyStackedOpeningCut (s : Schedule p) (claims : List StackClaim) :
    SkelP (verifyStackedOpeningCutS s claims) ([.sample] ++ skWhirS s) fun _ ↦ True := by
  exact (skel_require (StackedOk claims)).bind fun _ _ ↦ skel_sampleChallenge.bind fun c _ ↦
    skel_whirLevelsGF (16+p) 0 (config s) ⟨dot (powers c claims.length) (claims.map (·.2)), [], []⟩

theorem dec_verifyStackedOpeningCut (s : Schedule p) (claims : List StackClaim) :
    DecP (verifyStackedOpeningCutS s claims) id fun h ↦ decWhirCutS s (h.drop 1) := by
  exact DecP.congr (DecP.drop (skel_require _) fun _ _ ↦ DecP.drop skel_sampleChallenge
    fun _ _ ↦ dec_whirLevelsGF (16+p) 0 (config s) _ 0 rfl) fun _ ↦ rfl

def skCommitStackS (s : Schedule p) (lanes : ℕ) : List LeanVM.Protocol.EndToEnd.Sound.Op :=
  match config s with
  | level :: _ => [.commit (levelHeight (16+p) level) (2^level.fold) lanes]
  | [] => []

theorem skFront_root {s : Schedule p} (hs : Checked p s) :
    skCommitStackS s (rootRowWords 6) = [.commit (11+p) 64 43] := by
  obtain ⟨lv, rest, hc, hk, hr⟩ := root_geometry hs
  simp only [skCommitStackS, hc, levelHeight, hk, hr]
  rw [show 16+p-6+1 = 11+p by
    rw [Nat.add_comm 16 p, Nat.add_sub_assoc (by decide : 6 ≤ 16), Nat.add_assoc]
    exact Nat.add_comm p 11]
  rfl

theorem skel_root {s : Schedule p} (hs : Checked p s) :
    SkelP (root s) (skCommitStackS s (rootRowWords 6)) fun _ ↦ True := by
  obtain ⟨lv, rest, hc, hk, _⟩ := root_geometry hs
  rw [root, skCommitStackS, hc]
  simpa only [hk] using skel_readCommitment (levelHeight (16+p) lv) (2^lv.fold) (rootRowWords lv.fold)

theorem codes_thr {s : Schedule p} (hs : Checked p s) (i : ℕ)
    (hℓ : 1 ≤ (codes s i).ℓ) : (codes s i).deg < (codes s i).A :=
  descent_threshold hs i hℓ

theorem nbData_shape {s : Schedule p} (hs : Checked p s) {h : List Ev} {t : WhirTrace}
    (hd : decWhirCutS s h = some t) :
    (config s).length = (witnessCodes s).length ∧
      TraceShape (codes s) (config s).length t 0 ∧
      (traceRounds t).length = (roundStarts (16+p) 0 0 (config s)).length := by
  refine ⟨by simp [config, witnessCodes], ?_, (decLevels_rounds _ 0 0 _ hd).1⟩
  simpa only [Nat.zero_add] using decLevels_shape _ 0 0 _ hd (checked_ladder hs)

end MldsaGkr.WhirExt
