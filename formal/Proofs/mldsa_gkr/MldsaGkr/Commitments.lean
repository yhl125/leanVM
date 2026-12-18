import MldsaGkr.Profile
import Mathlib.Tactic.IntervalCases
import LeanVM.Protocol.EndToEnd.Sound.Moves

namespace MldsaGkr

variable {p : Nat}
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Sound VerifierProgram

def config (s : Schedule p) : List LeanVM.Parameters.Whir.Level :=
  s.levels.map levelConfig

theorem root_geometry {p} {s : Schedule p} (hs : Checked p s) :
    ∃ lv rest, config s = lv::rest ∧ lv.fold = 6 ∧ lv.logInvRate = 1 := by
  obtain ⟨ls⟩ := s
  cases ls with
  | nil => contradiction
  | cons lv rest =>
    obtain ⟨c,r,k,a,t,w⟩ := lv
    have geom := (Bool.and_eq_true _ _).mp hs |>.1
    simp only [geometry,Bool.and_eq_true,decide_eq_true_eq,ite_true] at geom
    exact ⟨_,_,rfl,geom.1.1.1,geom.1.1.2.2.1.symm⟩

/-- Each record occupies this many packed bit columns before stacking. -/
def packedWords : Nat := (2753663 + 63) / 64

def rootRowWords (fold : Nat) : Nat := (packedWords * 2^fold + 65535) / 65536

theorem rootRowWords_fit (fold : Nat) : rootRowWords fold ≤ 2^fold := by
  unfold rootRowWords
  change (43026 * 2^fold + 65535) / 65536 ≤ 2^fold
  lia

def root (s : Schedule p) : VerifierProgram Unit :=
  match config s with
  | [] => fail
  | level :: _ =>
    readCommitment (levelHeight (16+p) level) (2^level.fold) (rootRowWords level.fold)

abbrev validCount (n : Nat) := 1 ≤ n ∧ 40 + depth n ≤ 64

/-- The generated profile agrees with the stock WHIR ladder at depths 4 through 14. -/
theorem config_matches_stock_ladder {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 14) :
    LeanVM.Parameters.Whir.ladder (16+p) 1 = some (config (generated p)) := by
  interval_cases p <;> decide +kernel

set_option maxHeartbeats 4000000 in
/-- Both sets of certificates pass the deployed checker on the very same config. -/
theorem stock_certificates {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 14) :
    let cfg := config (generated p)
    LeanVM.Protocol.Whir.Params.chainChecks (16+p)
      ((generated p).levels.map levelCert) cfg = true ∧
    LeanVM.Protocol.Whir.Params.chainChecks (16+p)
      (LeanVM.Protocol.Whir.Params.certsOf (16+p) 1) cfg = true := by
  interval_cases p <;> decide +kernel

def plainOpening (s : Schedule p) (cs : List StackClaim) : VerifierProgram Unit := do
  require (StackedOk cs)
  let scales := powers (← sampleChallenge) cs.length
  whirLevels (16+p) (((config s).head?.map (·.fold)).getD 0)
    (fun x => dot scales (cs.map fun c => c.1 x)) 0 (config s) ⟨dot scales (cs.map (·.2)),[],[]⟩


theorem root_rows (s : Schedule p) : Rows (fun _ => True) (root s) := by
  unfold root
  split
  · trivial
  · exact Rows.commitP (rootRowWords_fit _)

theorem opening_rows (s : Schedule p) (cs : List StackClaim) :
    Rows (fun _ => True) (plainOpening s cs) :=
  Rows.bind (Moves.require _).rows fun _ _ =>
    Rows.bind Moves.sampleE.rows fun _ _ => rows_whirLevels _ _ _ _ _ _

end MldsaGkr
