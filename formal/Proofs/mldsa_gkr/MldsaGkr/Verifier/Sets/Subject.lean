import MldsaGkr.Verifier.Sets.History
import MldsaGkr.Verifier.Subject
import LeanVM.Protocol.EndToEnd.Front.PubEscape

namespace MldsaGkr.Verifier.Sets
open MldsaGkr.Profiles (Variant)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Complete

set_option genSizeOf false
set_option genInjectivity false

structure Subject (v : Variant) extends HeaderShape where
  winner : List Ev → Option (Candidate toHeaderShape.toShape)
  separated : List Ev → Prop
  point : List Ev → Option (Fin (17+toHeaderShape.depth) → E)
  answer : List Ev → Option E

variable {v : Variant}
abbrev Subject.depth (n : Subject v) := n.toHeaderShape.depth
abbrev Subject.size (n : Subject v) := n.toHeaderShape.size
theorem Subject.pow_depth (n : Subject v) : 2^n.depth = n.size := n.toHeaderShape.pow_depth

noncomputable def subject (v : Variant) (n : Nat) (ok : validCount v n) : Subject v :=
  let cap := ((native_preflight v n).mp ok).2.1
  ⟨⟨⟨n⟩, header_of_tag (n := n) (by omega)⟩,gStar v n,sep v n,
    oodPoint (17+depth n),oodAnswer (17+depth n)⟩

noncomputable def fixedSubject (v : Variant) (n : Bridge.StatementTree.Count) : Subject v :=
  subject v n.val (fixed_domain v (p := n.depth)
    ((validSize_iff ..).mpr ⟨⟨n.positive,n.bounded⟩,rfl⟩)).1

def Subject.good (n : Subject v) (d : Digest) (h : List Ev) :=
  ∃ q g, n.winner h = some q ∧ stackOf n.toHeaderShape.toShape n.depth q = some g ∧
    Bridge.Sets.PhysicalGood (params v) n.val (innerBytes d) g

def frozen (n : Subject v) (h₀ : List Ev) (_ : List Ev) : Set (Candidate n.toHeaderShape.toShape) :=
  {q | n.winner h₀ = some q}

theorem frozen_stable (n : Subject v) (h₀) : Stable (frozen n h₀) := fun _ _ _ => rfl

theorem frozen_card (n : Subject v) (h₀ h) : (frozen n h₀ h).ncard ≤ 1 := by
  apply Set.ncard_le_one_iff_subsingleton.mpr
  intro a ha b hb
  exact Option.some.inj (Eq.trans (Eq.symm ha) hb)

end MldsaGkr.Verifier.Sets
