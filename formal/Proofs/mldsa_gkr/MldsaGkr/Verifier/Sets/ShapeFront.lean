import MldsaGkr.Verifier.Sets.Program

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant layout)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open Fits (workOps)

def rowOps (v : Variant) (p : Nat) :=
  let k := (layout v).rowLog+p
  workOps (grindingBits (k+(layout v).equations+5)) ++ draws k ++ [.draw] ++ rounds 4 k ++
    (Data.rowTemplates v).flatMap (fun t => reads (t.columns - t.views)) ++ reads 11

theorem rowFit (v : Variant) (p : Nat) (β : E) (leaves : List PointClaim) :
    Fits (fun _ => True) (rowOps v p) (rowcheckFrag v p β leaves) := by
  unfold rowOps rowcheckFrag
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun _ _ => Fits.sample.seq fun _ _ => ?_
  have hs (c : E) := sumcheckFit 5 (by decide) (by decide) c (List.replicate ((layout v).rowLog+p) none)
  simp only [List.length_replicate] at hs
  refine (hs _).seq fun (_,_) _ => (mapFit (ops := fun t : Data.RowTemplate => reads (t.columns-t.views))
    (fun t => (Fits.reads _).weakening (fun _ _ => trivial)) (Data.rowTemplates v)).seq fun _ _ => ?_
  exact (Fits.reads 11).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial

def productPlan (v : Variant) (p : Nat) :=
  workOps (grindingBits (2^p*(layout v).degree)) ++ [.draw] ++ reads 6 ++
    (Data.productRhos v).flatMap fun k => productOps (k+p) 0

theorem productFit (v : Variant) (p : Nat) :
    Fits (fun _ => True) (productPlan v p) (productFrag v p) := by
  unfold productFrag productPlan
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => Fits.sample.seq fun _ _ => (Fits.reads 6).seq fun roots hr =>
    (Fits.check _).seq fun _ _ => ?_
  have he : (Data.productRhos v).length = 6 := by cases v <;> rfl
  have hzip := List.map_fst_zip (l₁ := Data.productRhos v) (l₂ := roots) (by omega)
  have heq := congrArg (List.flatMap (fun k => productOps (k+p) 0)) hzip
  rw [List.flatMap_map] at heq
  change Fits _ ((Data.productRhos v).flatMap (fun k => productOps (k+p) 0)) _
  rw [← heq]
  refine (mapFit (fun pair : Nat × E => (productLevelFit (pair.1+p) ([],pair.2))) _).lastSeq ?_
  exact fun _ _ => Fits.pure _ trivial

def keccakOps (v : Variant) (p : Nat) := Verifier.keccakOps (laneArg v p)

theorem keccakFit (v : Variant) (p : Nat) :
    Fits (fun k => k.inst.length = laneHeight v p ∧ k.out.length = 25)
      (keccakOps v p) (keccakFrag v p) := by
  rw [← lane_height]
  exact Verifier.keccakFit _

def linearOps (v : Variant) (p : Nat) :=
  workOps (grindingBits (20+p+(layout v).linearItems-1)) ++ draws 20 ++ draws p ++
    [.draw] ++ rounds 2 (23+p) ++ reads 64

theorem linearFit (v : Variant) (n p : Nat) (d os k cs) :
    Fits (fun _ => True) (linearOps v p) (lincheckFrag v n p d os k cs) := by
  unfold linearOps lincheckFrag
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws 20).seq fun _ _ => (Fits.draws p).seq fun _ _ =>
    Fits.sample.seq fun _ _ => ?_
  have hs (c : E) := sumcheckFit 3 (by decide) (by decide) c (List.replicate (23+p) none)
  simp only [List.length_replicate] at hs
  refine (hs _).seq ?_
  rintro ⟨_,_⟩ _
  exact (Fits.reads 64).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial

end MldsaGkr.Verifier.Sets
