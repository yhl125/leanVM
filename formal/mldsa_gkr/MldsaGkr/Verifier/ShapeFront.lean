import MldsaGkr.Verifier.ShapeRules
import MldsaGkr.Verifier.Linear

namespace MldsaGkr.Verifier

variable {α β : Type}
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open Fits (workOps)

abbrev reads (n : Nat) : List Op := List.replicate n .read
abbrev draws (n : Nat) : List Op := List.replicate n .draw
def rounds (width n : Nat) := (List.replicate n (reads width ++ [.draw])).flatten

attribute [local irreducible] sumcheck readScalars sampleChallenges require grindProofOfWork

theorem roundPolyFit (d : Nat) (hd : 2 ≤ d) (hu : d ≤ 8) (c : E) (e : Option E) :
    Fits (fun _ => True) (reads (d-1)) (sumcheckRoundPoly d c e) := by
  have hzero {m : Nat} (hm : m ≤ 8) : grindingBits m = 0 := by
    interval_cases m <;> decide
  cases e with
  | none =>
    unfold sumcheckRoundPoly
    have he : reads (d-1) = .read :: reads (d-2) := by
      have : d-1 = (d-2)+1 := by lia
      rw [this,reads,List.replicate_succ]
    rw [he,hzero (show d-1 ≤ 8 by lia)]
    exact Fits.scalar.seq fun _ _ => (Fits.reads _).lastSeq fun _ _ =>
      (Fits.grind 0).lastSeq fun _ _ => Fits.pure _ trivial
  | some e =>
    unfold sumcheckRoundPoly
    rw [hzero (show d-1+1 ≤ 8 by lia)]
    exact (Fits.reads _).lastSeq fun _ _ => (Fits.grind 0).lastSeq fun _ _ => Fits.pure _ trivial

theorem sumcheckFit (d : Nat) (hd : 2 ≤ d) (hu : d ≤ 8) (c : E) (es : List (Option E)) :
    Fits (fun x : List E × E => x.1.length = es.length) (rounds (d-1) es.length) (sumcheck c d es) := by
  induction es generalizing c with
  | nil => unfold sumcheck; exact Fits.pure _ rfl
  | cons e es ih =>
    unfold sumcheck
    rw [show rounds (d-1) (e::es).length = reads (d-1) ++ [.draw] ++ rounds (d-1) es.length by
      simp [rounds,List.replicate_succ]]
    simp only [List.append_assoc]
    refine (roundPolyFit d hd hu c e).seq fun msg _ => Fits.sample.seq fun z _ => ?_
    refine (ih (polyEval msg z)).lastSeq ?_
    rintro ⟨pt,v⟩ hx
    exact Fits.pure _ (by simpa using hx)

def productOps : Nat → Nat → List Op
  | 0, _ => []
  | i+1, k => rounds 2 k ++ reads 2 ++ [.draw] ++ productOps i (k+1)

theorem productLevelFit (i : Nat) (c : PointClaim) :
    Fits (fun _ => True) (productOps i c.1.length) (productLevels i c) := by
  induction i generalizing c with
  | zero => exact Fits.ret trivial
  | succ i ih =>
    obtain ⟨pt,v⟩ := c
    unfold productLevels productOps
    have h := sumcheckFit 3 (by decide) (by decide) v (pt.map some)
    simp only [List.length_map] at h
    simp only [List.append_assoc]
    refine h.seq ?_
    rintro ⟨x,y⟩ hx
    refine Fits.scalar.seq fun lo _ => Fits.scalar.seq fun hi _ =>
      (Fits.check (lo*hi = y)).seq fun _ _ => Fits.sample.seq fun e _ => ?_
    simpa only [List.length_cons,hx] using ih (e :: x, lo + e*(lo+hi))

theorem mapFit {f : α → VerifierProgram β} {ops : α → List Op}
    (h : ∀ a, Fits (fun _ => True) (ops a) (f a)) (xs : List α) :
    Fits (fun ys => ys.length = xs.length) (xs.flatMap ops) (xs.mapM f) := by
  induction xs with
  | nil => exact Fits.ret rfl
  | cons a as ih =>
    rw [List.mapM_cons,List.flatMap_cons]
    refine (h a).seq fun _ _ => ?_
    exact ih.lastSeq fun ys hy => Fits.pure _ (by simpa using hy)

def rowOps (p : Nat) := workOps (grindingBits (14+p+451+5)) ++ draws (14+p) ++ [.draw] ++ rounds 4 (14+p) ++
        Data.rowTemplates.flatMap (fun t => reads (t.columns - t.views)) ++ reads 11

theorem rowFit (p : Nat) (β : E) (leaves : List PointClaim) :
    Fits (fun _ => True)
      (rowOps p)
      (rowcheckFrag p β leaves) := by
  unfold rowOps rowcheckFrag
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun _ _ => Fits.sample.seq fun _ _ => ?_
  have hs (c : E) := sumcheckFit 5 (by decide) (by decide) c (List.replicate (14+p) none)
  simp only [List.length_replicate] at hs
  refine (hs _).seq fun (_,_) _ => (mapFit (ops := fun t : Data.RowTemplate => reads (t.columns-t.views))
    (fun t => (Fits.reads _).weakening (fun _ _ => trivial)) Data.rowTemplates).seq fun _ _ => ?_
  exact (Fits.reads 11).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial

end MldsaGkr.Verifier
