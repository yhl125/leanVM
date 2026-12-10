import MldsaGkr.Soundness.Whir
import LeanVM.Protocol.EndToEnd.Sound.NoBadProb
import LeanVM.Protocol.EndToEnd.Sound.SeedFreshProb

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

theorem grindSum_opening (s : Schedule p) :
    grindSum ([.sample] ++ skWhirS s) = levelsBits (config s) :=
  grindSum_skLevels (16+p) 0 0 (config s)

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

theorem codes_thr {s : Schedule p} (hs : Checked p s) (i j : ℕ) (hj : 1 ≤ j)
    (hℓ : j ≤ (codes s i).ℓ) : (codes s i).deg + 3 ≤ (codes s i).thr j :=
  descent_threshold hs i j hj hℓ

private theorem folds_in_levels {C : ℕ → LevelCode} {ε : ENNReal} (i : ℕ) :
    ∀ (ls : List LeanVM.Parameters.Whir.Level), LadderOK C ε i ls →
      ∀ j < ls.length, (C (i+j)).ℓ ≤ 2 ^ (C (i+j)).κ
  | [], _, _, hj => by simp at hj
  | [lv], h, j, hj => by
    have : j = 0 := by simpa using hj
    subst j
    simpa using h.2.2.hℓκ
  | lv :: next :: rest, h, 0, _ => by simpa using h.2.2.1.hℓκ
  | lv :: next :: rest, h, j+1, hj => by
    rw [show i + (j+1) = (i+1)+j by ac_rfl]
    exact folds_in_levels (i+1) (next :: rest) h.2.2.2 j (by simpa using hj)

theorem codes_fold_le {s : Schedule p} (hs : Checked p s) (i : ℕ) :
    (codes s i).ℓ ≤ 2 ^ (codes s i).κ := by
  by_cases hi : i < (config s).length
  · simpa using folds_in_levels 0 _ (checked_ladder hs) i hi
  · have ho : (witnessCodes s).length ≤ i := by simpa [config, witnessCodes] using Nat.le_of_not_gt hi
    unfold codes
    rw [List.getD_eq_default _ _ ho]
    decide

theorem nbData_shape {s : Schedule p} (hs : Checked p s) {h : List Ev} {t : WhirTrace}
    (hd : decWhirCutS s h = some t) :
    (config s).length = (witnessCodes s).length ∧
      TraceShape (codes s) (config s).length t 0 ∧
      (traceRounds t).length = (roundStarts (16+p) 0 0 (config s)).length := by
  refine ⟨by simp [config, witnessCodes], ?_, (decLevels_rounds _ 0 0 _ hd).1⟩
  simpa only [Nat.zero_add] using decLevels_shape _ 0 0 _ hd (checked_ladder hs)

end MldsaGkr.WhirExt
