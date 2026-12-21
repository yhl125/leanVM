import MldsaGkr.Verifier.Sets.Subject
import MldsaGkr.Verifier.Sets.Schedule
import MldsaGkr.Contraction.Sets.Correspondence

namespace MldsaGkr.Contraction.Sets

open LeanVM.Protocol (Digest256)

theorem wide_program (v : Profiles.Variant) (n : Nat) (h : admitted (.wide v) n)
    (d : Digest256) :
    let subj := Verifier.Sets.subject v n h
    subj.val = n ∧ subj.depth = depth n ∧
    Verifier.Fits (fun _ => True) (Verifier.Sets.programOps v (Profiles.schedule v subj.depth))
      (innerProgram (.wide v) n d) :=
  ⟨rfl,rfl,Verifier.Sets.programFit (Verifier.Sets.preflight_eq v h) d⟩

theorem single_program {X : Type} (g : Program) (vm : Machine X) (h : Implements g vm) :
    (∀ l n, admitted l n → LC g vm l n) ∧ NC g vm ∧
    (∀ a, vm.enough g.image a →
      ((executes g vm a ∧ vm.checkRoot g.image a) ↔
       (verifyNode g original a ∧ finalCheck g a))) :=
  ⟨single_LC g vm h,single_NC g vm h,root_iff g vm h⟩

end MldsaGkr.Contraction.Sets
