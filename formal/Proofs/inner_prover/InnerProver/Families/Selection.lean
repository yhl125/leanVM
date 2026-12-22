import InnerProver.Fixed.All

namespace MldsaGkr.Prover.Families

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier (selectionLayer)
open SelectionHandoff (Output Pred Point publicWeights)
open Fixed

-- Track both the samples and the full folded row so the replay identifies every tap.
private theorem replay_pairs {n : Nat} (raw : Nat → E) (i : Nat) (r : Fin n → E)
    (v : Bits n → Pred → PairRow E) :
    let u := fun j : Fin n => raw (i+j.val)
    replay raw (phase bindPairs store (pairMsg (fun _ : Pred => 1)) r v) i =
      some (i+n,List.ofFn u,folded bindPairs u v) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have cache (a : Bits n → Pred → PairRow E) : (cacheCube store a).read = a := by
      funext b
      simp only [cacheCube, Vector.get_ofFn, Function.comp_apply, Equiv.symm_apply_apply, store_eq]
    rw [phase]
    simp only [Script.bind_eq, Script.pure_eq, replay_bind, replay_send, Option.bind_some,
      Script.sampleE, replay, cache, ih, List.ofFn_succ, folded, Fin.tail_def, Fin.val_zero,
      Fin.val_succ, Nat.add_zero, Nat.add_assoc, Nat.add_comm 1]

-- The two equalities used by Fixed.slots_complete also identify the concrete return on a tape.
local macro "slotEnd" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `InnerProver.Fixed.Slots `MldsaGkr.Prover.Fixed.end_slots))
local macro "slotWire" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `InnerProver.Fixed.Slots `MldsaGkr.Prover.Fixed.slot_wire))

attribute [local irreducible] LeanVM.Protocol.Whir.Complete.Follows selectionArray

/-- At butterfly index 3 the ten consecutive draws replace just the slot.
selectionArray evaluates the public masks and adds the fixed taps at weight one. -/
theorem selection_handoff {h t : Nat} (B : Predecessor (High h t) 227)
    (a : Output → E) (μ : Lane → E) (pt : SelectionHandoff.Pack E h t)
    (cs : Commits) (raw : Nat → E) (i : Nat) :
    let c := wireClaim ⟨scalar (fourth B) μ (flatPoint pt) a, flatPoint pt, μ, a⟩
    let u : Point E := fun j => raw (i+j.val)
    let r := flatPoint {pt with slot := u}
    let w := publicWeights a u
    let next := wireClaim ⟨scalar B μ r w, r, μ, w⟩
    Follows (fun cs' x y => cs' = cs ∧ x = y ∧ TrueClaim B y)
      (slots B c) (selectionLayer (4+h) 227 c) cs ∧
    replay raw (slots B c) i = some (i+10,next) ∧
    next.point = c.point.take h ++ List.ofFn u ++ c.point.drop (h+10) ∧
    next.weights = (selectionArray (c.weights.getD · 0) u).toList := by
  intro c u r w next
  refine ⟨slots_complete B ⟨scalar (fourth B) μ (flatPoint pt) a,flatPoint pt,μ,a⟩ rfl cs,
    ?_, (slotWire pt u).2.symm, by simp only [next, w, c, wireClaim, selection_weights]⟩
  have parts : segments (h := h) (t := t) (flatPoint pt) = pt := by simp [segments, flatPoint]
  obtain ⟨hw,hv⟩ := slotEnd B a μ pt u
  simp only [c, slots, wireClaim, vector_ofFn, parts, slotTable_eq, Script.bind_eq,
    Script.pure_eq, replay_bind, replay_pairs, Option.bind_some, replay]
  have hp := (slotWire pt u).2
  dsimp only [u] at hp hw hv
  simp only [hw, hv, hp, next, w, r, u, wireClaim]

end MldsaGkr.Prover.Families
