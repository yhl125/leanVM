import InnerProver.Families.Boundary
import InnerProver.Families.Origin
import InnerProver.Families.Selection

namespace MldsaGkr.Prover

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Bridge.InnerRelation (BFTables PWTable)
open MldsaGkr.Proof.Protocol
open Families

/-- The cast expresses the padded depth as four lane bits plus the remaining
signature bits. It does not change the supplied stack. -/
def familiesScript (p : Nat) (lo : 4 ≤ p) (g : Stack (2^p)) :
    Script (List InputsMsg × List (List E)) :=
  runList (h := p-4) ((show p = 4+(p-4) by omega) ▸ g) families

private theorem script_add (h : Nat) (lo : 4 ≤ 4+h) (g : Stack (2^(4+h))) :
    familiesScript (4+h) lo g = runList g families := by
  have eq (t : Nat) (he : 4+h = 4+t) : runList (h := t) (he ▸ g) families = runList g families := by
    obtain rfl := Nat.add_left_cancel he
    rfl
  exact eq _ (show 4+h = 4+(4+h-4) by omega)

/-- Reassociate the family fragment with any continuation in reducedClaims. -/
theorem families_bind {α : Type} (p : Nat) (next : List InputsMsg → VerifierProgram α) :
    (familyInputs p families).bind next = (do
      let b8 ← Verifier.gadgetFrag p .eightButterflies
      let b4 ← Verifier.gadgetFrag p .fourButterflies
      let b1 ← Verifier.gadgetFrag p .oneButterfly
      let pw ← Verifier.gadgetFrag p .pw
      next [b8,b4,b1,pw]) := by
  simp only [familyInputs, families, List.mapM_cons, List.mapM_nil, stage,
    VerifierProgram.bind_eq, VerifierProgram.bind_assoc, VerifierProgram.pure_eq, VerifierProgram.ret_bind]

attribute [local irreducible] LeanVM.Protocol.Whir.Complete.Follows

/-- Preserve the commitment list and hand off all 25 true rows in verifier order.
The point list stays local to the script. -/
theorem families_complete (p : Nat) (lo : 4 ≤ p) (_hi : p ≤ 24) (g : Stack (2^p))
    (bf : BFTables g) (pw : PWTable g) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b ∧ Boundaries g b ∧
      a.2.map List.length = List.replicate 8 (p+9) ++ List.replicate 8 (p+8) ++
        List.replicate 8 (p+6) ++ List.replicate 13 (p+6) ∧
      (a.2.flatMap (fun pt => pt.drop 4)).length = 37*p+114 ∧
      (a.2.any zeroDenominator = true ↔ (0 : E) ∈ a.2.flatMap (fun pt => pt.drop 4)))
      (familiesScript p lo g) (familyInputs p families) cs := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le lo
  rw [script_add]
  refine Follows.mono ?_ _ _ _ (list_complete g bf pw families cs)
  rintro _ a b ⟨rfl,eq,ok,lens⟩
  have hp : a.2.map List.length = lengths (4+h-4) families := by
    rwa [show 4+h-4 = h by omega]
  exact ⟨rfl,eq,boundaries ok,hp.trans (lengths_eq _ lo),exposed_count _ lo _ hp,zero_iff _⟩

/-- For every completed walk, identify every incoming point and every charged occurrence
by its absolute index. The initial offset is the number of samples before this fragment. -/
theorem families_origin (p : Nat) (lo : 4 ≤ p) (_hi : p ≤ 24) (g : Stack (2^p))
    (raw : Nat → E) (i : Nat) (events : List Ev) (he : Fixed.AtOffset raw i events)
    (vs : List InputsMsg) (pts : List (List E))
    (hw : (familiesScript p lo g).walk events = some (.ret (vs,pts))) :
    let r := route (p-4) families i
    r.stop = i + (Fixed.draws events).length ∧ pts = r.recorded.map (List.map raw) ∧
    (indices p i).length = 37*p+114 ∧
    (∀ j ∈ indices p i, i ≤ j ∧ j < i + (Fixed.draws events).length) ∧
    pts.flatMap (fun pt => pt.drop 4) = (indices p i).map raw ∧
    (pts.any zeroDenominator = true ↔ ∃ j ∈ indices p i, raw j = 0) := by
  obtain ⟨out,run⟩ := list_origin (h := p-4) ((show p = 4+(p-4) by omega) ▸ g) families raw i
  obtain ⟨eq,stop⟩ := Fixed.replay_walk raw _ _ _ _ _ _ he run hw
  cases eq
  have flat : ((route (p-4) families i).recorded.map (List.map raw)).flatMap (fun pt => pt.drop 4) =
      (indices p i).map raw := by
    simp only [indices, List.flatMap_map, List.map_flatMap, List.map_drop]
  refine ⟨stop, rfl, indices_length p lo i, fun j hj => stop ▸ indices_bounds p i j hj, flat, ?_⟩
  rw [zero_iff, flat, List.mem_map]

end MldsaGkr.Prover
