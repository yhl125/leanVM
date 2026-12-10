import MldsaGkr.Verifier.ShapeFront
import LeanVM.Protocol.Verifier.Phases

namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open Fits (workOps)
attribute [local irreducible] sumcheck readScalars sampleChallenges require grindProofOfWork

theorem commitFit (h w : Nat) {r : Nat} : Fits (fun _ => True) [.commit h w] (readCommitment h w r) :=
  .commit (.ret trivial)

theorem queryFit (i : Nat) (ps : List Nat) : Fits (fun _ => True) [.query] (queryOpenings i ps) :=
  .query (fun _ => .ret trivial)

def chunks (depth : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f+1,n => if n = 0 then 0 else 1 + chunks depth f (n - min (128/depth) n)

theorem queriesFit (depth fuel n : Nat) :
    Fits (fun _ => True) (draws (chunks depth fuel n)) (sampleQueriesAux depth fuel n) := by
  induction fuel generalizing n with
  | zero => exact Fits.pure _ trivial
  | succ fuel ih =>
    unfold sampleQueriesAux chunks
    split
    · exact Fits.pure _ trivial
    · rw [Nat.add_comm 1,draws,List.replicate_succ]
      exact Fits.sample.seq fun _ _ => (ih _).lastSeq fun _ _ => Fits.pure _ trivial

def foldOps : List Op := reads 4 ++ workOps Whir.foldGrindingBits ++ draws 2

theorem singleFoldFit (s : WhirState) :
    Fits (fun t : WhirState × FoldRound => t.1.alphas.length = s.alphas.length+1)
      foldOps (foldRound s) := by
  unfold foldRound foldOps
  exact Fits.scalar.seq fun _ _ => Fits.scalar.seq fun _ _ => Fits.scalar.seq fun _ _ =>
    Fits.scalar.seq fun _ _ => (Fits.grind Whir.foldGrindingBits).seq fun _ _ =>
    Fits.sample.seq fun _ _ => Fits.sample.lastSeq fun _ _ => Fits.pure _ (by simp)

theorem foldsFit (n : Nat) (s : WhirState) :
    Fits (fun t : WhirState × List FoldRound => t.1.alphas.length = s.alphas.length+n)
      ((List.replicate n foldOps).flatten) (foldRounds n s) := by
  induction n generalizing s with
  | zero => exact Fits.pure _ rfl
  | succ n ih =>
    rw [foldRounds,List.replicate_succ,List.flatten_cons]
    refine (singleFoldFit s).seq ?_
    rintro ⟨s',r⟩ hs
    refine (ih s').lastSeq ?_
    rintro ⟨s'',rs⟩ ht
    exact Fits.pure _ (by change s''.alphas.length = _; change s'.alphas.length = _ at hs;
                            change s''.alphas.length = _ at ht; lia)

def whirOps (logN : Nat) : Nat → List Whir.Level → List Op
  | _, [] => []
  | used, level::rest =>
    let k := level.fold
    let mu := logN-(used+k)
    let depth := mu+level.logInvRate
    let queries := draws (chunks depth level.queries level.queries)
    (List.replicate k foldOps).flatten ++ (match rest with
      | [] => reads (2^mu+k) ++ workOps Whir.queryGrindingBits ++ queries ++ [.query] ++ rounds 2 mu
      | next::_ =>
        let sh := (levelHeight mu next, 2*2^next.fold)
        [.commit sh.1 sh.2] ++ reads k ++ workOps Whir.oodGrindingBits ++ draws mu ++ [.read] ++
          workOps Whir.queryGrindingBits ++ queries ++ [.draw,.query] ++ whirOps logN (used+k) rest)

theorem whirFit (logN lane : Nat) (eb : List E → E) (cfg : List Whir.Level) (i : Nat) (s : WhirState) :
    Fits (fun _ => True) (whirOps logN s.alphas.length cfg) (whirLevels logN lane eb i cfg s) := by
  induction cfg generalizing i s with
  | nil => exact Fits.fail
  | cons lv rest ih =>
    rw [whirOps.eq_def,whirLevels.eq_def]
    dsimp only
    refine (foldsFit lv.fold s).seq ?_
    rintro ⟨s',rs⟩ hs
    change s'.alphas.length = s.alphas.length+lv.fold at hs
    rw [← hs]
    cases rest with
    | nil =>
      dsimp only
      simp only [List.append_assoc]
      refine (Fits.reads _).seq fun _ _ => (Fits.grind Whir.queryGrindingBits).seq fun _ _ =>
        (queriesFit _ _ _).seq fun _ _ => (queryFit _ _).seq fun _ _ =>
        (Fits.check _).seq fun _ _ => ?_
      have ht := sumcheckFit 3 (by decide) (by decide) s'.claim (List.replicate (logN-s'.alphas.length) none)
      rw [List.length_replicate] at ht
      refine ht.lastSeq ?_
      rintro ⟨_,_⟩ _
      exact (Fits.check _).weakening (fun _ _ => trivial)
    | cons next tail =>
      dsimp only
      simp only [List.append_assoc]
      refine (commitFit _ _).seq fun _ _ => (Fits.reads lv.fold).seq fun _ _ =>
        (Fits.grind Whir.oodGrindingBits).seq fun _ _ => (Fits.draws _).seq fun _ _ =>
        Fits.scalar.seq fun _ _ => (Fits.grind Whir.queryGrindingBits).seq fun _ _ =>
        (queriesFit _ _ _).seq fun _ _ => Fits.sample.seq fun _ _ =>
        (queryFit _ _).seq fun _ _ => ?_
      have go (st : WhirState) (he : st.alphas.length = s'.alphas.length) := he ▸ ih (i+1) st
      exact go _ rfl

def openingOps (p : Nat) := [.draw] ++ whirOps (16+p) 0 ((Whir.ladder (16+p) 1).getD [])

theorem openingFit (p : Nat) (cs : List StackClaim) :
    Fits (fun _ => True) (openingOps p) (openingFrag p cs) := by
  unfold openingFrag openingOps verifyStackedOpening
  refine (Fits.check _).seq fun _ _ => Fits.sample.seq fun _ _ => ?_
  unfold verifyWhir
  cases h : Whir.ladder (16+p) 1 with
  | none => exact Fits.fail
  | some cfg => exact whirFit (16+p) _ _ cfg 0 ⟨_,[],[]⟩

end MldsaGkr.Verifier
