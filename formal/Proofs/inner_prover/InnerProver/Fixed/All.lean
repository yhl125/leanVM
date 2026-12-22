import InnerProver.Fixed.Erase
import InnerProver.Fixed.Indices

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open MldsaGkr.Verifier (GadgetClaim)

/-- The list can be passed directly to a union bound. There is no choice
of an index based on a sample, nor any assumption about repeated values. -/
theorem zero_iff (raw : Nat → E) (s : Plan) (pts : List (List E))
    (hp : pts = s.recorded.map (List.map raw)) :
    (pts.any (fun point => (point.drop 4).any (fun r => r == 0)) = true ↔
      ∃ j ∈ s.exposed, raw j = 0) := by
  subst pts
  simp only [List.any_eq_true, List.mem_map, Plan.exposed, List.mem_flatMap, beq_iff_eq]
  constructor
  · rintro ⟨_, ⟨xs,hxs,rfl⟩, y, hy, rfl⟩
    rw [← List.map_drop] at hy
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hy
    exact ⟨j,⟨xs,hxs,hj⟩,eq⟩
  · rintro ⟨j, ⟨xs,hxs,hj⟩, eq⟩
    refine ⟨_, ⟨xs,hxs,rfl⟩, raw j, ?_, eq⟩
    rw [← List.map_drop]
    exact List.mem_map.mpr ⟨j,hj,rfl⟩

/-- Provenance for the scalar history at any absolute offset in the full
transcript. Both the list of indices and its end depend only on the
circuit and dimensions. The starting tape segment need not be nonzero. -/
theorem coordinate_origin {h t inputs n : Nat} (B : Predecessor (High h t) inputs)
    (C : Circuit inputs n) (raw : Nat → E) (i : Nat) (events : List Ev)
    (he : AtOffset raw i events) (out : GadgetClaim) (pts : List (List E))
    (hw : (core B C).walk events = some (.ret (out,pts))) :
    let s := plan h t C i
    s.stop = i + (draws events).length ∧ out.point = s.point.map raw ∧
    pts = s.recorded.map (List.map raw) ∧
    pts.flatMap (fun p => p.drop 4) = s.exposed.map raw ∧
    (pts.any (fun point => (point.drop 4).any (fun r => r == 0)) = true ↔
      ∃ j ∈ s.exposed, raw j = 0) := by
  obtain ⟨a,ps,run,hp,hm⟩ := core_origin raw i B C
  obtain ⟨eq,stop⟩ := replay_walk raw _ _ _ _ _ _ he run hw
  cases eq
  refine ⟨stop,hp,hm,?_,zero_iff raw _ _ hm⟩
  simp only [hm, Plan.exposed, List.flatMap_map, List.map_flatMap, List.map_drop]

/-- The actual netlist and incoming width at every padded depth. The
union bound counts occurrences, without any independence premise. -/
theorem family_origin (p : Nat) (lo : 4 ≤ p) (_hi : p ≤ 24) (f : TerminalDraw.Family)
    (B : Predecessor (High (p-4) (memberBits f)) (inputWidth f))
    (raw : Nat → E) (i : Nat) (events : List Ev) (he : AtOffset raw i events)
    (out : GadgetClaim) (pts : List (List E))
    (hw : (core B (net f)).walk events = some (.ret (out,pts))) :
    let s := plan (p-4) (memberBits f) (net f) i
    pts = s.recorded.map (List.map raw) ∧
    s.exposed.length = count (net f) * (p + 2 + memberBits f) ∧
    (∀ j ∈ s.exposed, i ≤ j ∧ j < i + (draws events).length) ∧
    (pts.any (fun point => (point.drop 4).any (fun r => r == 0)) = true ↔
      ∃ j ∈ s.exposed, raw j = 0) := by
  obtain ⟨stop,_,eq,_,zero⟩ := coordinate_origin B (net f) raw i events he out pts hw
  exact ⟨eq, by rw [exposed_length, show High (p-4) (memberBits f) - 4 =
    p+2+memberBits f by unfold High; omega],
    fun j hj => stop ▸ exposed_bounds _ _ _ i j hj, zero⟩

end MldsaGkr.Prover.Fixed
