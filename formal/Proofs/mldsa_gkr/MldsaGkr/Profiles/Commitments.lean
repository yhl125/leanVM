import MldsaGkr.Profiles.Schedule
import MldsaGkr.Verifier.ShapeWhir
import LeanVM.Protocol.Verifier.Cost

namespace MldsaGkr.Profiles
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Sound VerifierProgram MldsaGkr.Verifier

variable {p : Nat}
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rowWords (base words fold : Nat) := (words * 2^fold + (2^base - 1)) / 2^base

def rootFor (base words : Nat) (s : Schedule p) : VerifierProgram Unit :=
  match config s with
  | [] => fail
  | lv :: _ => readCommitment (levelHeight (base+p) lv) (2^lv.fold) (rowWords base words lv.fold)

def openingFor (base : Nat) (s : Schedule p) (cs : List StackClaim) : VerifierProgram Unit := do
  require (StackedOk cs)
  let scales := powers (← sampleChallenge) cs.length
  whirLevels (base+p) (((config s).head?.map (·.fold)).getD 0)
    (fun x => dot scales (cs.map fun c => c.1 x)) 0 (config s) ⟨dot scales (cs.map (·.2)),[],[]⟩

theorem commitments_44 (s : Schedule p) (cs : List StackClaim) (f : Nat) :
    rootRowWords f = rowWords 16 packedWords f ∧ root s = rootFor 16 packedWords s ∧
    plainOpening s cs = openingFor 16 s cs := ⟨rfl,rfl,rfl⟩

theorem root_geometry (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) :
    ∃ lv rest, config (schedule x p) = lv::rest ∧ lv.fold = 6 ∧ lv.logInvRate = 1 ∧
      levelHeight (17+p) lv = p+12 := by
  have h : Checked (p+1) (generated (p+1)) := by
    have hc := (checked x lo hi).1
    unfold CheckedFor at hc
    rw [(checked x lo hi).2, show 17+p = 16+(p+1) by omega] at hc
    exact hc
  obtain ⟨lv, rest, eq, hf, hr⟩ := MldsaGkr.root_geometry h
  refine ⟨lv,rest,?_,hf,hr,?_⟩
  · exact (congrArg (List.map levelConfig) (checked x lo hi).2).trans eq
  · rw [levelHeight, hf, hr]
    omega

theorem root_shape (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) :
    rootFor 17 (layout x).words (schedule x p) =
      readCommitment (p+12) 64 (layout x).live := by
  obtain ⟨lv,rest,eq,hf,_,height⟩ := root_geometry x lo hi
  rw [rootFor,eq]
  dsimp only
  rw [height,hf]
  cases x <;> rfl

def openingSteps (s : Schedule p) : List Op := [.draw] ++ whirOps (17+p) 0 (config s)

def CommitmentFacts (x : Variant) (p : Nat) (cs : List StackClaim) : Prop :=
    let s := schedule x p
    let rt := rootFor 17 (layout x).words s
    Rows (fun _ => True) rt ∧ Fits (fun _ => True) [.commit (p+12) 64] rt ∧
    Rows (fun _ => True) (openingFor 17 s cs) ∧
    Fits (fun _ => True) (openingSteps s) (openingFor 17 s cs)

theorem commitment_rows (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) (cs : List StackClaim) :
    CommitmentFacts x p cs := by
  dsimp only [CommitmentFacts]
  rw [root_shape x lo hi]
  refine ⟨Rows.commitP (by cases x <;> decide),commitFit _ _,?_,?_⟩
  · exact Rows.bind (Moves.require _).rows fun _ _ =>
      Rows.bind Moves.sampleE.rows fun _ _ => rows_whirLevels _ _ _ _ _ _
  · exact (Fits.check _).seq fun _ _ => Fits.sample.seq fun _ _ =>
      whirFit (17+p) _ _ (config (schedule x p)) 0 ⟨_,[],[]⟩

def capDepth (h t : Nat) :=
  h - 6 * ((h - max 2 (LeanVM.log2Ceil t - 5)) / 6)

def windowOK (lv : Level) : Bool :=
  let h := lv.1 + lv.2.1
  let c := capDepth h (levelConfig lv).queries
  decide (2 ≤ c ∧ c ≤ 8 ∧ 6 ≤ h-c ∧ h-c ≤ 30 ∧ (h-c)%6 = 0 ∧ 192%h ≤ 28)

def shapes (s : Schedule p) :=
  (p+12,64) :: (openingSteps s).filterMap fun op => match op with
    | .commit h w => some (h,w)
    | _ => none

def work (os : List Op) := os.filterMap fun op => match op with
  | .work g => some g
  | _ => none

/-- Compare the Merkle operations, including later commitments, with both the
    stored heights and the progression obtained from the level dimensions. -/
abbrev Geometry (x : Variant) (p : Nat) : Prop :=
  let s := schedule x p
  let cfg := config s
  let mu := 17+p
  cfg.map (fun lv => (lv.fold,lv.logInvRate)) = LeanVM.Parameters.Whir.ladderShape mu 1 ∧
  cfg.length = 1 + (mu-11+3)/4 ∧ cfg.length ≤ 9 ∧
  shapes s = (row x p).shapes ∧
  shapes s = (List.range cfg.length).map (fun i => (p+12-i, if i = 0 then 64 else 48)) ∧
  (shapes s).map Prod.fst = s.levels.map (fun lv => lv.1 + lv.2.1) ∧
  stackHeightLE (p+12) mu cfg = true ∧ whirHeightsLE (p+12) mu cfg = true ∧
  queryDepthsLE mu cfg = true ∧ s.levels.all windowOK = true ∧
  s.levels.map (fun lv => capDepth (lv.1 + lv.2.1) (levelConfig lv).queries) = (row x p).caps ∧
  work (openingSteps s) = List.replicate cfg.length 17 ∧
  (openingSteps s).count .query = cfg.length

theorem geometry (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) : Geometry x p := by
  have all : (List.range' 4 20).all (fun i => decide (Geometry x i)) = true := by
    cases x <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p (in_range lo hi))

end MldsaGkr.Profiles
