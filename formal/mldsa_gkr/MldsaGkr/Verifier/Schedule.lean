import MldsaGkr.Verifier.Execution
import MldsaGkr.Verifier.ShapeGkr
import MldsaGkr.Verifier.ShapeGadget
import MldsaGkr.Verifier.ShapeWhir

namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open Fits (workOps)
attribute [local irreducible] readScalars sampleChallenges require grindProofOfWork
  gadgetFrag productFrag keccakFrag rowcheckFrag lincheckFrag

def rootShape (p : Nat) : Nat × Nat := (commitShapeOf (16+p) 1).getD (0,0)
def rootOp (p : Nat) : Op := .commit (rootShape p).1 (rootShape p).2

theorem rootFit (p : Nat) : Fits (fun _ => True) [rootOp p] (rootFrag p) := by
  rw [rootFrag,commitStack_eq]
  unfold rootOp rootShape
  cases commitShapeOf (16+p) 1 with
  | none => exact Fits.fail
  | some sh => exact commitFit sh.1 sh.2

def oodOps (p : Nat) := workOps Whir.oodGrindingBits ++ draws (16+p) ++ [.read]
def ringOps := workOps Whir.batchGrindingBits ++ draws 16

theorem oodFit (p : Nat) : Fits (fun _ => True) (oodOps p) (oodFrag p) := by
  unfold oodOps oodFrag readOod
  rw [List.append_assoc]
  exact (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun _ _ =>
    Fits.scalar.lastSeq fun _ _ => Fits.pure _ trivial

theorem ringFit (r s : List E) : Fits (fun _ => True) ringOps (ringSwitch r s) := by
  unfold ringSwitch ringOps
  exact (Fits.grind _).seq fun _ _ => (Fits.draws 16).lastSeq fun _ _ => Fits.pure _ trivial

def reduceOps (p : Nat) := oodOps p ++ productPlan p ++ rowOps p ++ keccakOps p ++
  familyOps p .eightButterflies ++ familyOps p .fourButterflies ++ familyOps p .oneButterfly ++ familyOps p .pw ++ linearOps p ++
  ringOps ++ ringOps

theorem reductionsFit (n p : Nat) (hp : 4 ≤ p) (d : Digest) :
    Fits (fun _ => True) (reduceOps p) (reducedClaims n p d) := by
  unfold reduceOps reducedClaims
  simp only [List.append_assoc]
  refine (oodFit _).seq fun _ _ => (productFit _).seq ?_
  rintro ⟨β,leaves⟩ _
  refine (rowFit p β leaves).seq fun _ _ => (keccakFit p).seq fun _ _ =>
    (gadgetFit p hp .eightButterflies).seq fun _ _ => (gadgetFit p hp .fourButterflies).seq fun _ _ =>
    (gadgetFit p hp .oneButterfly).seq fun _ _ => (gadgetFit p hp .pw).seq fun _ _ =>
    (linearFit n p _ _ _ _).seq ?_
  rintro ⟨r,s⟩ _
  exact (ringFit r s).seq fun _ _ => (ringFit _ _).lastSeq fun _ _ => Fits.pure _ trivial

def programOps (p : Nat) := (reads 4 ++ [rootOp p] ++ reduceOps p) ++ openingOps p

theorem programFit (n p : Nat) (hp : 4 ≤ p) (d : Digest) :
    Fits (fun _ => True) (programOps p) (innerProgram n p d) := by
  have hshape : Fits (fun _ => True) (reads 4) (shapeFrag n p) := by
    unfold shapeFrag
    exact (Fits.reads _).lastSeq fun _ _ => (Fits.check _).weakening (fun _ _ => trivial)
  unfold innerProgram frontClaims programOps
  refine Fits.seq (Q := fun _ => True) ?_ ?_
  · rw [List.append_assoc]
    exact (Fits.check _).seq fun _ _ => hshape.seq fun _ _ =>
      (rootFit _).seq fun _ _ => reductionsFit n p hp d
  · exact fun cs _ => (openingFit p cs).lastSeq fun _ _ => Fits.pure _ trivial

end MldsaGkr.Verifier
