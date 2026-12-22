import InnerProver.Families.Monitor

namespace MldsaGkr.Prover.Families

open LeanVM.Parameters LeanVM.Protocol.Compile
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction TerminalDraw GadgetLayer
open MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier (GadgetClaim)
open Fixed

variable {h : Nat}

private theorem finish_origin (g : Stack (2^(4+h))) (f : Family) (c : GadgetClaim)
    (raw : Nat → E) (i : Nat) :
    ∃ v, replay raw (finish g f c) i = some (i,v) := by
  unfold finish
  split
  · exact ⟨_,rfl⟩
  · simp only [LeanVM.Prover.Script.bind_eq, replay_bind, replay_send, Option.bind_some]
    exact ⟨_,rfl⟩

/-- The eight sends following each butterfly core consume no samples. The next
joint draw starts at the previous stop, even if selection copied an earlier draw. -/
theorem list_origin (g : Stack (2^(4+h))) (fs : List Family) (raw : Nat → E) (i : Nat) :
    let r := route h fs i
    ∃ vs, replay raw (runList g fs) i = some (r.stop,vs,r.recorded.map (List.map raw)) := by
  induction fs generalizing i with
  | nil => exact ⟨[],rfl⟩
  | cons f fs ih =>
    let s := plan h (memberBits f) (net f) i
    obtain ⟨c,pts,coreRun,_,points⟩ := core_origin raw i (inputs g f) (net f)
    obtain ⟨v,finishRun⟩ := finish_origin g f c raw s.stop
    obtain ⟨vs,later⟩ := ih s.stop
    dsimp only [s] at finishRun later
    refine ⟨v::vs, ?_⟩
    simp only [runList, runFamily, LeanVM.Prover.Script.bind_eq, LeanVM.Prover.Script.pure_eq,
      replay_bind, coreRun, Option.bind_some, finishRun, replay, later, route, List.map_append, points]

/-- The index vector expected by the coin bound, in execution order. -/
def index (p : Nat) (lo : 4 ≤ p) (i : Nat) (j : Fin (37*p+114)) : Nat :=
  (indices p i).get (j.cast (indices_length p lo i).symm)

theorem index_list (p : Nat) (lo : 4 ≤ p) (i : Nat) :
    List.ofFn (index p lo i) = indices p i := by
  apply List.ext_getElem
  · rw [List.length_ofFn, indices_length p lo]
  · intro j hj hj'
    rw [List.getElem_ofFn]
    rfl

end MldsaGkr.Prover.Families
