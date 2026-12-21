import MldsaGkr.Contraction.Sets.Correspondence

namespace MldsaGkr.Security128.Sets.Contract

open LeanVM.Parameters
open MldsaGkr.Contraction (MapId Args Table Cursor stored indexed unrolled sequential)
open MldsaGkr.Contraction.Sets

theorem field_size : Fintype.card E = 2^192 := Security128.Contract.field_size

theorem maps :
    (lanes.map fun l => ((publicMaps l).length, (calls l).length)) =
      [(21,37),(21,37),(22,38)] ∧
    ∀ l, (publicMaps l).Nodup ∧ ((calls l).filter MapId.selector).length = 3 := by
  have counts (l : Lane) :
      ((publicMaps l).length, (calls l).length) =
        (21 + (if l.tag = 0x14 then 1 else 0), 37 + (if l.tag = 0x14 then 1 else 0)) :=
    Prod.ext (inventory l).1 (inventory l).2.2.1
  refine ⟨?_,fun l => ⟨(inventory l).2.1,(inventory l).2.2.2.1⟩⟩
  rw [List.map_congr_left (fun l _ => counts l)]
  rfl

theorem map_identity (l : Lane) (m : MapId) (v : Args E) :
    Contraction.Sets.generated l m v = reference l m v := generator_correct l m v

theorem schedule (l : Lane) (p : Nat) (start : Cursor) (d : Nat → E) :
    (rhos l).length = 6 ∧ forest l stored p = forest l indexed p ∧
    (∀ r ∈ frontRuns l p ++ backRuns l p, r.grind = 0) ∧
    transcript l unrolled p = transcript l sequential p ∧
    plan l (genCall l) p start = plan l (refCall l) p start ∧
    ((plan l (genCall l) p start).2.map fun x => Contraction.Sets.generated l x.id (args l x d)) =
    ((plan l (refCall l) p start).2.map fun x => reference l x.id (args l x d)) :=
  ⟨by rw [tree_logs]; rcases l with _|(_|_) <;> rfl, six_trees l p, no_work l p,
    transcript_addresses l p, plan_addresses l p start, all_calls l p start d⟩

/-- The same operands give the same observations for arbitrary scalar and draw tables. -/
theorem contraction_extra (l : Lane) (p : Nat) (s : Table E) :
    {d : Table E | observe l (compiledForms l) p s d ≠ observe l (original l) p s d} = ∅ :=
  Set.eq_empty_of_forall_notMem fun d h => h (observation_eq l p s d)

theorem single_program192 {X : Type} (g : Program) (vm : Machine X) (h : Implements g vm) :
    (∀ l n, admitted l n → LC g vm l n) ∧ NC g vm ∧
    (∀ a, vm.enough g.image a →
      ((executes g vm a ∧ vm.checkRoot g.image a) ↔
       (verifyNode g original a ∧ finalCheck g a))) :=
  ⟨Contraction.Sets.single_LC g vm h, Contraction.Sets.single_NC g vm h,
    Contraction.Sets.root_iff g vm h⟩

end MldsaGkr.Security128.Sets.Contract
