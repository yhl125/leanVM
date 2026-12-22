import InnerProver.Families.Run

namespace MldsaGkr.Prover

open LeanVM.Parameters

/-- The initial lane split already removed four draws. The first four coordinates
of the remaining point use direct coefficients in the packed rounds. -/
def zeroDenominator (point : List E) : Bool := (point.drop 4).any (fun r => r == 0)

end MldsaGkr.Prover

namespace MldsaGkr.Prover.Families

open LeanVM.Parameters
open MldsaGkr.Reduction TerminalDraw GadgetLayer
open MldsaGkr.Proof.Protocol

theorem lengths_eq (p : Nat) (lo : 4 ≤ p) :
    lengths (p-4) families = List.replicate 8 (p+9) ++ List.replicate 8 (p+8) ++
      List.replicate 8 (p+6) ++ List.replicate 13 (p+6) := by
  change List.replicate 8 (High (p-4) 3) ++ (List.replicate 8 (High (p-4) 2) ++
    (List.replicate 8 (High (p-4) 0) ++ List.replicate 13 (High (p-4) 0))) = _
  simp only [show High (p-4) 3 = p+9 by unfold High; omega,
    show High (p-4) 2 = p+8 by unfold High; omega,
    show High (p-4) 0 = p+6 by unfold High; omega, List.append_assoc]

theorem zero_iff (pts : List (List E)) :
    pts.any zeroDenominator = true ↔ (0 : E) ∈ pts.flatMap (fun pt => pt.drop 4) := by
  simp [zeroDenominator, List.mem_flatMap]

theorem exposed_count {α : Type} (p : Nat) (lo : 4 ≤ p) (pts : List (List α))
    (hp : pts.map List.length = lengths (p-4) families) :
    (pts.flatMap (fun pt => pt.drop 4)).length = 37*p+114 := by
  have len : (pts.flatMap (fun pt => pt.drop 4)).length =
      ((pts.map List.length).map (fun n => n-4)).sum := by
    clear hp
    induction pts with
    | nil => rfl
    | cons pt pts ih => simp only [List.flatMap_cons, List.length_append, List.length_drop,
        List.map_cons, List.sum_cons, ih]
  rw [len, hp, lengths_eq p lo]
  simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  omega

/-- The combined schedule is independent of the stack and all sample values. -/
structure Route where
  stop : Nat
  recorded : List (List Nat)

def route (h : Nat) : List Family → Nat → Route
  | [], i => ⟨i, []⟩
  | f :: fs, i =>
    let s := Fixed.plan h (memberBits f) (net f) i
    let r := route h fs s.stop
    ⟨r.stop, s.recorded ++ r.recorded⟩

theorem route_spec (h : Nat) (fs : List Family) (i : Nat) :
    let r := route h fs i
    i ≤ r.stop ∧ r.recorded.map List.length = lengths h fs ∧
      ∀ xs ∈ r.recorded, ∀ j ∈ xs, i ≤ j ∧ j < r.stop := by
  induction fs generalizing i with
  | nil => simp [route,lengths]
  | cons f fs ih =>
    let s := Fixed.plan h (memberBits f) (net f) i
    obtain ⟨le,_,left⟩ := Fixed.plan_bounds h (memberBits f) (net f) i
    obtain ⟨next,lens,right⟩ := ih s.stop
    rw [route]
    refine ⟨le.trans next, ?_, ?_⟩
    · rw [List.map_append, Fixed.plan_lengths, lens]
      rfl
    · intro xs hx j hj
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨a,b⟩ := left xs hx j hj
        exact ⟨a, b.trans_le next⟩
      · obtain ⟨a,b⟩ := right xs hx j hj
        exact ⟨le.trans a, b⟩

/-- Drop per point, including the result of each slot replacement. -/
def indices (p i : Nat) : List Nat :=
  (route (p-4) families i).recorded.flatMap (fun xs => xs.drop 4)

theorem indices_length (p : Nat) (lo : 4 ≤ p) (i : Nat) :
    (indices p i).length = 37*p+114 :=
  exposed_count p lo _ (route_spec (p-4) families i).2.1

theorem indices_bounds (p i j : Nat) (hj : j ∈ indices p i) :
    i ≤ j ∧ j < (route (p-4) families i).stop := by
  obtain ⟨xs,hx,hm⟩ := List.mem_flatMap.mp hj
  exact (route_spec (p-4) families i).2.2 xs hx j (List.mem_of_mem_drop hm)

end MldsaGkr.Prover.Families
