import MldsaGkr.Verifier.ShapeFront
namespace MldsaGkr.Verifier
open LeanVM (log2Ceil)

variable {α β : Type}
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram
open Fits (workOps)
attribute [local irreducible] sumcheck readScalars sampleChallenges require grindProofOfWork

def fixedOps (n gates : Nat) := reads productBits ++ workOps (grindingBits (productBits-1)) ++
  [.draw] ++ rounds 2 n ++ rounds 3 (log2Ceil gates) ++ reads 3 ++ [.draw]

theorem fixedFit (width layer c) :
    Fits (fun d : GadgetClaim => d.point.length = c.point.length) (fixedOps c.point.length layer.length)
      (fixedLayer width layer c) := by
  unfold fixedOps fixedLayer
  simp only [List.append_assoc]
  refine (Fits.reads productBits).seq fun _ _ => (Fits.check _).seq fun _ _ =>
    (Fits.grind (grindingBits (productBits-1))).seq fun _ _ => Fits.sample.seq fun _ _ => ?_
  have norm (v : E) := sumcheckFit 3 (by decide) (by decide) v (c.point.map some)
  have pos (v : E) := sumcheckFit 4 (by decide) (by decide) v (List.replicate (log2Ceil layer.length) none)
  simp only [List.length_map,List.length_replicate] at norm pos
  refine (norm _).seq ?_
  rintro ⟨x,v⟩ hx
  refine (pos _).seq ?_
  rintro ⟨_,_⟩ _
  exact Fits.scalar.seq fun _ _ => Fits.scalar.seq fun _ _ => Fits.scalar.seq fun _ _ =>
    (Fits.check _).seq fun _ _ => (Fits.grind (grindingBits 2)).seq fun _ _ =>
    Fits.sample.lastSeq fun _ _ => Fits.pure _ hx

theorem selectionFit (p w : Nat) (c : GadgetClaim) (hl : p-4+10 ≤ c.point.length) :
    Fits (fun d : GadgetClaim => d.point.length = c.point.length) (rounds 2 10)
      (selectionLayer p w c) := by
  unfold selectionLayer
  have h := sumcheckFit 3 (by decide) (by decide) c.value (((c.point.drop (p-4)).take 10).map some)
  simp only [List.length_map,List.length_take,List.length_drop,Nat.min_eq_left (by lia : 10 ≤ c.point.length-(p-4))] at h
  refine h.lastSeq ?_
  rintro ⟨u,v⟩ hu
  apply Fits.pure
  change ((c.point.take (p-4) ++ u) ++ c.point.drop (p-4+10)).length = _
  simp only [List.length_append,List.length_take,List.length_drop] at *
  lia

theorem foldFit {f : β → α → VerifierProgram β} {Q : β → Prop} {ops : α → List Op}
    (hf : ∀ b, Q b → ∀ a, Fits Q (ops a) (f b a)) (xs : List α) (b : β) (hb : Q b) :
    Fits Q (xs.flatMap ops) (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact Fits.pure _ hb
  | cons a as ih => exact (hf b hb a).seq fun b' h' => ih b' h'

def gadgetOps (p : Nat) (f : Family) (layers : List (List α)) (extra : Nat) :=
  let k := p+10+extra
  let bits := k+log2Ceil (layers.getLast?.getD []).length
  workOps (grindingBits bits) ++ draws bits ++ [.read] ++
    (layers.zipIdx.reverse.flatMap fun (layer,i) =>
      if f != .pw && i == 3 then rounds 2 10 else fixedOps (k-4) layer.length) ++
    (if f = .pw then [] else reads 8)

theorem gadgetWithFit (p : Nat) (hp : 4 ≤ p) (f : Family) (layers inputs extra) :
    Fits (fun _ => True) (gadgetOps p f layers extra) (gadgetWith p f layers inputs extra) := by
  unfold gadgetWith gadgetOps
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun r hr => Fits.scalar.seq fun _ _ =>
    (Fits.check _).seq fun _ _ => ?_
  let k := p+10+extra
  let Q := fun d : GadgetClaim => d.point.length = k-4
  refine (foldFit (Q := Q) (fun c hc (layer,i) => ?_) _ _ ?_).seq ?_
  · change ((r.take k).drop 4).length = k-4
    simp [hr,k]
  · intro c _
    split
    · exact Fits.pure _ trivial
    · exact (Fits.reads 8).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial

  · split
    · have h := selectionFit p ((inputs :: layers.map List.length).getD i 0) c (by change c.point.length = k-4 at hc; dsimp [k] at hc; lia)
      exact h.weakening fun _ hv => hv.trans hc
    · have h := fixedFit ((inputs :: layers.map List.length).getD i 0) layer c
      change c.point.length = k-4 at hc
      rw [hc] at h
      exact h

def familyOps (p : Nat) : Family → List Op
  | .eightButterflies => gadgetOps p .eightButterflies Data.butterfly 3 | .fourButterflies => gadgetOps p .fourButterflies Data.butterfly 2
  | .oneButterfly => gadgetOps p .oneButterfly Data.butterfly 0 | .pw => gadgetOps p .pw Data.pointwise 0

theorem gadgetFit (p : Nat) (hp : 4 ≤ p) (f : Family) :
    Fits (fun _ => True) (familyOps p f) (gadgetFrag p f) := by
  cases f <;> exact gadgetWithFit _ hp _ _ _ _

def linearOps (p : Nat) := workOps (grindingBits (20+p+685-1)) ++ draws 20 ++ draws p ++
  [.draw] ++ rounds 2 (22+p) ++ reads 64

theorem linearFit (n p : Nat) (d os k cs) :
    Fits (fun _ => True) (linearOps p) (lincheckFrag n p d os k cs) := by
  unfold linearOps lincheckFrag
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws 20).seq fun _ _ => (Fits.draws p).seq fun _ _ =>
    Fits.sample.seq fun _ _ => ?_
  have hs (v : E) := sumcheckFit 3 (by decide) (by decide) v (List.replicate (22+p) none)
  simp only [List.length_replicate] at hs
  refine (hs _).seq ?_
  rintro ⟨_,_⟩ _
  exact (Fits.reads 64).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial

end MldsaGkr.Verifier
