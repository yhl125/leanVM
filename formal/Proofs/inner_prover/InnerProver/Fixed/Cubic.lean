import InnerProver.Fixed.Quadratic

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open Finset

variable {n : Nat}

private def second (κ : E) (l h : PositionRow E) : E :=
  l.w * ((h.x-l.x)*(h.y-l.y)) +
    (h.w-l.w) * (κ*(h.z-l.z) + l.x*(h.y-l.y) + (h.x-l.x)*l.y)

private def third (l h : PositionRow E) : E :=
  (h.w-l.w) * ((h.x-l.x)*(h.y-l.y))

def posMsg (κ : E) (_ : Fin n → E) (v : Bits (n+1) → PositionRow E) : List E :=
  let l := fun b => v (Fin.cons false b)
  let h := fun b => v (Fin.cons true b)
  [cubeSum fun b => gateValue κ (l b),
   cubeSum fun b => second κ (l b) (h b),
   cubeSum fun b => third (l b) (h b)]

private theorem cubic (κ x : E) (l h : PositionRow E) :
    ((third l h * x + second κ l h) * x +
      (gateValue κ l + gateValue κ h + (second κ l h + third l h))) * x + gateValue κ l =
      gateValue κ (PositionRow.bind x l h) := by
  rw [add_comm (gateValue κ l) (gateValue κ h), ← CharTwo.sub_eq_add (gateValue κ h),
      ← CharTwo.sub_eq_add (_ - _)]
  unfold second third gateValue PositionRow.bind ProductTreeStep.blend
  dsimp only
  ring

private def unitWeight (_ : E) (_ : Bool) : E := 1

private theorem total_pos (κ : E) (r : Fin n → E) (v : Bits n → PositionRow E) :
    total unitWeight (gateValue κ) r v = ∑ b, gateValue κ (v b) := by
  simp [total, weighted, unitWeight]

private theorem pos_read (cs : Commits) (c a b d : E) :
    Follows (fun cs' _ z => cs' = cs ∧ z = [a, c + (b+d), b, d])
      (Script.sendList [a,b,d]) (sumcheckRoundPoly 4 c none) cs := by
  simp [sumcheckRoundPoly, VerifierProgram.readScalars, VerifierProgram.readScalar,
    VerifierProgram.bind, Follows, Script.sendList, sumE]

theorem position_step (κ : E) (r : Fin (n+1) → E) (v : Bits (n+1) → PositionRow E)
    (cs : Commits) :
    Follows (fun cs' _ coeff => cs' = cs ∧ ∀ x, polyEval coeff x =
      ∑ b, gateValue κ (bindTable PositionRow.bind x v b))
      (Script.sendList (posMsg κ (Fin.tail r) v))
      (sumcheckRoundPoly 4 (∑ b, gateValue κ (v b)) none) cs := by
  rw [posMsg]
  refine Follows.mono ?_ _ _ _ (pos_read cs _ _ _ _)
  rintro _ _ _ ⟨rfl, rfl⟩
  refine ⟨rfl, fun x => ?_⟩
  have split : (∑ b, gateValue κ (v b)) =
      (∑ b, gateValue κ (v (Fin.cons false b))) + ∑ b, gateValue κ (v (Fin.cons true b)) := by
    rw [← total_pos κ r, total, weighted_cons]
    simp [weighted, unitWeight, Fin.tail_def]
  simp only [split, cubeSum_eq, polyEval, List.foldr_cons, List.foldr_nil, zero_mul, zero_add,
    sum_mul, ← sum_add_distrib, bindTable]
  exact sum_congr rfl fun _ _ => cubic _ _ _ _

theorem position_complete (κ : E) (v : Bits n → PositionRow E) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b.1 ∧ b.1.length = n ∧
      a.2 = folded PositionRow.bind (fun i => b.1.getD i.val 0) v ∧ b.2 = gateValue κ a.2)
      (phase PositionRow.bind Cache.mk (posMsg κ) (fun _ => 0) v)
      (sumcheck (∑ b, gateValue κ (v b)) 4 (List.replicate n none)) cs := by
  have step := phase_complete PositionRow.bind Cache.mk (fun _ => rfl) (posMsg κ)
    unitWeight (gateValue κ) 4 (fun _ => none)
    (fun r w cs => by simp only [total_pos]; exact position_step κ r w cs)
    (fun _ => 0) v cs
  simpa [total_pos] using step

end MldsaGkr.Prover.Fixed
