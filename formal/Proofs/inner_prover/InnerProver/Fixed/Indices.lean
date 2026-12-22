import InnerProver.Fixed.Core

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

variable {h t inputs n : Nat}

def Plan.exposed (s : Plan) : List Nat :=
  s.recorded.flatMap (fun ix => ix.drop 4)

private theorem schedule_bounds (ops : List LayerOp) (first i : Nat)
    (ix : List Nat) (le : first ≤ i) (ok : ∀ j ∈ ix, first ≤ j ∧ j < i) :
    let p := schedule h t ops i ix
    i ≤ p.stop ∧ (∀ j ∈ p.point, first ≤ j ∧ j < p.stop) ∧
      ∀ xs ∈ p.recorded, ∀ j ∈ xs, first ≤ j ∧ j < p.stop := by
  induction ops generalizing i ix with
  | nil => exact ⟨le_rfl, ok, by simp [schedule]⟩
  | cons op ops ih =>
    rcases op with ⟨width, _|gates⟩
    · rw [schedule]
      have step := ih (i+10) (ix.take h ++ List.range' i 10 ++ ix.drop (h+10))
        (by omega) (by
          intro j hj
          simp only [List.mem_append, List.mem_range'_1] at hj
          rcases hj with (hl|hm)|hr
          · have := ok j (List.mem_of_mem_take hl)
            omega
          · omega
          · have := ok j (List.mem_of_mem_drop hr)
            omega)
      exact ⟨(Nat.le_add_right i 10).trans step.1,step.2⟩
    · rw [schedule]
      have step := ih (i+1+High h t+Nat.clog 2 gates.length+1) (List.range' (i+1) (High h t))
        (by omega) (by
          intro j hj
          rw [List.mem_range'_1] at hj
          omega)
      have inc := Nat.le_trans (n := i) (by omega) step.1
      refine ⟨inc,step.2.1,List.forall_mem_cons.mpr ⟨?_,step.2.2⟩⟩
      intro j hj
      exact ⟨(ok j hj).1, (ok j hj).2.trans_le inc⟩

theorem plan_bounds (h t : Nat) (C : Circuit inputs n) (i : Nat) :
    let p := plan h t C i
    i ≤ p.stop ∧ (∀ j ∈ p.point, i ≤ j ∧ j < p.stop) ∧
      ∀ xs ∈ p.recorded, ∀ j ∈ xs, i ≤ j ∧ j < p.stop := by
  let k := High h t
  have step := schedule_bounds (h := h) (t := t) (layerCode C) i (i+(4+k+Nat.clog 2 n))
    (List.range' (i+4) k) (by omega) (by
      intro j hj
      rw [List.mem_range'_1] at hj
      omega)
  exact ⟨(Nat.le_add_right ..).trans step.1,step.2⟩

theorem exposed_bounds (h t : Nat) (C : Circuit inputs n) (i j : Nat)
    (hj : j ∈ (plan h t C i).exposed) : i ≤ j ∧ j < (plan h t C i).stop := by
  obtain ⟨xs,hxs,mem⟩ := List.mem_flatMap.mp hj
  exact (plan_bounds h t C i).2.2 xs hxs j (List.mem_of_mem_drop mem)

private theorem schedule_lengths (C : Circuit inputs n) (i : Nat) (ix : List Nat)
    (len : ix.length = High h t) :
    (schedule h t (layerCode C) i ix).recorded.map List.length =
      List.replicate (count C) (High h t) := by
  induction C generalizing i ix with
  | input => rfl
  | fixed prev L ih =>
    simp only [layerCode, schedule, count, List.map_cons, List.replicate_succ, len]
    exact congrArg (High h t :: ·) (ih _ _ List.length_range')
  | select prev ih =>
    rw [layerCode, schedule, count]
    apply ih
    simp only [List.length_append, List.length_drop, List.length_take, List.length_range', len, High]
    omega

theorem plan_lengths (h t : Nat) (C : Circuit inputs n) (i : Nat) :
    (plan h t C i).recorded.map List.length = List.replicate (count C) (High h t) :=
  schedule_lengths C _ _ List.length_range'

theorem exposed_length (h t : Nat) (C : Circuit inputs n) (i : Nat) :
    (plan h t C i).exposed.length = count C * (High h t - 4) := by
  rw [Plan.exposed, List.length_flatMap]
  have eq (xs : List Nat) : (xs.drop 4).length = (fun x => x - 4) (List.length xs) :=
    List.length_drop
  simp only [eq]
  change ((plan h t C i).recorded.map ((fun x : Nat => x-4) ∘ List.length)).sum = _
  rw [← List.map_map, plan_lengths, List.map_replicate, List.sum_replicate, smul_eq_mul]

end MldsaGkr.Prover.Fixed
