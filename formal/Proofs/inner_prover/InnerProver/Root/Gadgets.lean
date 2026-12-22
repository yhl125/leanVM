import InnerProver.Root.Views

namespace MldsaGkr.Prover.PackedEq
open Bridge Bridge.Records Bridge.PhysicalGadgets Bridge.StageZero

variable {P : Nat} {g a : Stack P} (h : PackedEq g a) (i : Fin P)
include h

private theorem planeBit_eq (base b : Nat) (r : Fin 1024)
    (hb : base + 1024*b + r.val < 2753663) :
    planeBit g i base b r = planeBit a i base b r := by
  simp only [planeBit]
  split
  · rw [h _ (interleaved_lt i _ (by change _ < 43026; omega))]
  · rfl

private theorem response_eq (j : Fin 4) (t : Fin 256) (b : Nat) (hb : b < 23) :
    zdAffine (zdCol g i j t) b = zdAffine (zdCol a i j t) b := by
  have e : (zdTaps b).map (zdCol g i j t) = (zdTaps b).map (zdCol a i j t) := by
    apply List.map_congr_left
    intro c hc
    apply h.planeBit_eq
    simp only [zdTaps] at hc
    split_ifs at hc <;> simp at hc <;> omega
  simpa only [List.foldl_map, zdAffine] using
    congrArg (fun xs => List.foldl (· ^^ ·) (0x1e000.testBit b) xs) e

private theorem initial_eq (m : Fin 13) (t : Fin 256) (b : Nat) (hb : b < 23) :
    initial g i m t b = initial a i m t b := by
  unfold initial
  split
  · exact h.response_eq i _ _ _ hb
  split
  · exact h.planeBit_eq i _ _ _ (by omega)
  split
  · simp only [pkBit, sourceBit, h.address_eq]
  · have e : BallCells.current g i 39 t = BallCells.current a i 39 t := by
      simp only [BallCells.current, BallCells.col, show ¬11 < 11 by decide,
        show ¬12 < 11 by decide, ite_false]
      exact Prod.ext (h.plane_eq i _ (by simp; omega)) (h.plane_eq i _ (by simp; omega))
    rw [e]

theorem stage_eq (m : Fin 13) (s : Fin 9) (t : Fin 256) (b : Nat) (hb : b < 23) :
    stageBit g i m s t b = stageBit a i m s t b := by
  unfold stageBit
  split
  · exact h.initial_eq i m t b hb
  · exact h.plane_eq i _ (by unfold outputBase; omega)

private theorem bf_eq (m : Fin 13) (s : Fin 8) (j : Fin 128) :
    bfInput g i m s j = bfInput a i m s j := by
  funext b
  unfold bfInput
  split_ifs <;> first
    | rfl
    | exact h.stage_eq i _ _ _ _ (by omega)
    | exact h.plane_eq i _ (by unfold auxBase; omega)

private theorem pw_eq (r : Fin 4) (t : Fin 256) :
    pwInput g i r t = pwInput a i r t := by
  funext b
  simp only [pwInput, quotientBit, quotientBase]
  split_ifs <;> simp (disch := omega) only [h.stage_eq, h.plane_eq]

theorem bfRows_eq : bfRows g = bfRows a := by
  funext idx
  simp only [bfRows, h.bf_eq]

theorem pwRows_eq : pwRows g = pwRows a := by
  funext idx
  simp only [pwRows, h.pw_eq]

end MldsaGkr.Prover.PackedEq
