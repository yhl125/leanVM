import MldsaGkr.Verifier.ShapeLedger

namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile VerifierProgram

variable {α : Type}

theorem reachedAfter {P : VerifierProgram α} {h : List Ev} (hr : P.Reachable h) : ∃ q, P.after h = some q := by
  cases hr with
  | nil => exact ⟨P,by simp [VerifierProgram.after]⟩
  | read x _ ha | sample x _ ha | grind _ ha | commit x _ ha _ | query _ ha _ =>
    rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after]

theorem shapesOf (h : List Ev) :
    (h.map EvOp).filterMap Op.commitShape = (commits h).map (fun c => (c.1,c.2.1)) := by
  induction h with
  | nil => rfl
  | cons e es ih => cases e <;> simp [EvOp,Op.commitShape,commits,List.filterMap_cons,ih]

theorem shaped {P : VerifierProgram α} {h : List Ev} (hr : P.Reachable h) :
    ∀ c ∈ commits h, WellShaped c.2.1 c.2.2 := by
  induction hr with
  | nil => simp [commits]
  | read _ _ _ ih | sample _ _ _ ih | grind _ _ ih | query _ _ _ ih =>
    simpa [commits_append,commits] using ih
  | commit W _ _ hw ih =>
    intro c hc
    simp only [commits_append,commits,List.mem_append,List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact ih c hc
    · exact hw

end MldsaGkr.Verifier
