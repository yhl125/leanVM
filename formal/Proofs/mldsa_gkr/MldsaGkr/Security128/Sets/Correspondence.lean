import MldsaGkr.Security128.Sets.Contraction
import MldsaGkr.Security128.Sets.Image

namespace MldsaGkr.Security128.Sets.Contract

open LeanVM LeanVM.Semantics
open MldsaGkr.Contraction.Sets

variable {X : Type}

theorem single_NC (g : Program) (vm : Machine X) (h : Implements g vm) : NC g vm :=
  Contraction.Sets.single_NC g vm h

theorem single_LC (g : Program) (vm : Machine X) (h : Implements g vm)
    (l : Lane) (n : Nat) (hn : admitted l n) : LC g vm l n :=
  Contraction.Sets.single_LC g vm h l n hn

theorem execution_iff (g : Program) (vm : Machine X) (h : Implements g vm)
    (a : Node) (fits : vm.enough g.image a) :
    executes g vm a ↔ verifyNode g original a :=
  Contraction.Sets.execution_iff g vm h a fits

theorem root_iff (g : Program) (vm : Machine X) (h : Implements g vm)
    (a : Node) (fits : vm.enough g.image a) :
    (executes g vm a ∧ vm.checkRoot g.image a) ↔ (verifyNode g original a ∧ finalCheck g a) :=
  Contraction.Sets.root_iff g vm h a fits

/-- Sound decoding needs no fit assumption. Keep the same child list and root check. -/
theorem decoded (g : Program) (vm : Machine X) (h : Implements g vm)
    {a : Node} {prog : LeanIsaProgram} {input : PublicInput} (run : executes g vm a)
    (words : bytecodeWords prog = g.image.bytecode) (pub : publicInputDigest input = a.publicInput) :
    CommonStatement g.image a prog input ∧ a.children.length < 17 ∧
    totalSlots a ≤ 214748364 ∧ (∀ c ∈ a.children, CheckedEdge g a c) ∧
    ((∀ l, a.rawML l = 0) → noDirect a) ∧ (vm.checkRoot g.image a ↔ finalCheck g a) := by
  obtain ⟨x,hx,hd,_⟩ := run
  have nc := single_NC g vm h x hx
  rw [hd] at nc
  obtain ⟨_,⟨_,ok⟩,_,edges,off,root⟩ := nc
  exact ⟨node_statement h.bound ok words pub,(child_bounds ok).1,(child_bounds ok).2.2,
    edges,off,root⟩

theorem conditional (g : Program) (vm : Machine X) (h : Implements g vm) :
    (∀ l n, admitted l n → LC g vm l n) ∧ NC g vm ∧
    (∀ a, vm.enough g.image a →
      ((executes g vm a ∧ vm.checkRoot g.image a) ↔
       (verifyNode g original a ∧ finalCheck g a))) :=
  single_program192 g vm h

end MldsaGkr.Security128.Sets.Contract
