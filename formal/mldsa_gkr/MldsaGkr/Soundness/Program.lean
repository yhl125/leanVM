import MldsaGkr.FixedTableSize
import MldsaGkr.Verifier.Execution

namespace MldsaGkr

variable {p : Nat}
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile VerifierProgram

def front (n : Nat) (s : Schedule (depth n)) (d : MldsaGkr.Verifier.Digest) := do
  require (validCount n)
  shapeFrag n (depth n)
  root s
  reducedClaims n (depth n) d

/-- Execute the supplied WHIR ladder and keep the trace produced by its level interpreter. -/
def openingG (s : Schedule p) (claims : List StackClaim) : VerifierProgram Whir.Sound.WhirTrace := do
  require (StackedOk claims)
  let scales := powers (← sampleChallenge) claims.length
  Whir.Sound.whirLevelsG (16+p) (((config s).head?.map (·.fold)).getD 0)
    (fun x => dot scales (claims.map fun c => c.1 x)) 0 (config s)
    ⟨dot scales (claims.map (·.2)), [], []⟩

def programG (n : Nat) (s : Schedule (depth n)) (d : MldsaGkr.Verifier.Digest) := do
  let cs ← front n s d
  let tr ← openingG s cs
  return (true, tr)

def program (n : Nat) (s : Schedule (depth n)) (d : MldsaGkr.Verifier.Digest) : VerifierProgram Bool :=
  (programG n s d).bind fun r => ret r.1

theorem program_off_tag {n} (outside : ¬ 40 + depth n ≤ 64) (s : Schedule (depth n)) (d) :
    program n s d = .fail := by
  simp only [program, programG, front, validCount, outside, and_false, require, ite_false,
    VerifierProgram.bind_eq, VerifierProgram.bind]

def witnessCodes (s : Schedule p) : List Whir.Params.Lv :=
  s.levels.map fun (c, r, k, a, _, ws) => (c, r, k, a, ws)

/-- The ghost predicates use the same agreement thresholds and affine witnesses at each level. -/
theorem fixed_table_witnessCodes {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 12) :
    Whir.Params.levelsOf (16+p) 1 = witnessCodes (generated p) := by
  interval_cases p <;> rfl

theorem fixed_table_depth {n : Nat} (hi : n ≤ 4096) : depth n ≤ 12 :=
  (depth_le_iff n 12).mpr ⟨by decide,hi⟩

theorem fixed_table_trace {n : Nat} (hn : 1 ≤ n) (hi : n ≤ 4096) (d : MldsaGkr.Verifier.Digest) :
    programG n (generated (depth n)) d = innerProgramG n (depth n) d := by
  have cap := fixed_table_depth hi
  have cfg := config_matches_stock_ladder (depth_ge n) cap
  have valid : validSize n (depth n) = true :=
    (validSize_iff ..).mpr ⟨⟨hn,hi⟩,rfl⟩
  have hr : root (generated (depth n)) = rootFrag (depth n) := by
    unfold root rootFrag commitStack
    rw [cfg]
    obtain ⟨lv, rest, hc, hk, _⟩ := root_geometry (profile n hn (by lia)).property
    change config (generated (depth n)) = lv::rest at hc
    simp [hc, hk, LeanVM.Protocol.Verifier.liftOption, VerifierProgram.bind]
  have guard : 1 ≤ n ∧ 40 + depth n ≤ 64 := ⟨hn, by lia⟩
  have frontEq : front n (generated (depth n)) d = frontClaims n (depth n) d := by
    simp only [front,validCount,frontClaims,valid,require,guard,and_self,ite_true,hr]
  have openEq (cs) : openingG (generated (depth n)) cs =
      Whir.Sound.verifyStackedOpeningG (16+depth n) 1 cs := by
    unfold openingG Whir.Sound.verifyStackedOpeningG Whir.Sound.verifyWhirG
    rw [cfg]
    rfl
  simp only [programG,innerProgramG,frontEq,openEq]

theorem fixed_table_program {n : Nat} (hn : 1 ≤ n) (hi : n ≤ 4096) (d : MldsaGkr.Verifier.Digest) :
    program n (generated (depth n)) d = innerProgram n (depth n) d := by
  rw [program,fixed_table_trace hn hi,innerProgramG_eq]

end MldsaGkr
