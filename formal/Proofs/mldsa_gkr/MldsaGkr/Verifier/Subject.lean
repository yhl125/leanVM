import MldsaGkr.Verifier.History
import MldsaGkr.Header

namespace MldsaGkr.Verifier
open MldsaGkr (HeaderShape)
open MldsaGkr.Bridge MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd

/-- Data frozen at the first out-of-domain answer and used by the deterministic and interactive stages. -/
structure Subject extends HeaderShape where
  winner : List Ev → Option (Column (16+toHeaderShape.depth))
  separated : List Ev → Prop
  point : List Ev → Option (Fin (16+toHeaderShape.depth) → E)
  answer : List Ev → Option E

instance : Coe Subject HeaderShape := ⟨Subject.toHeaderShape⟩
instance : Coe Subject StatementTree.Shape := ⟨fun n => n.toHeaderShape.toShape⟩
abbrev Subject.size (n : Subject) := n.toHeaderShape.size
abbrev Subject.depth (n : Subject) := n.toHeaderShape.depth
theorem Subject.pow_depth (n : Subject) : 2^n.depth = n.size := n.toHeaderShape.pow_depth

noncomputable instance : Coe Count Subject where
  coe n := ⟨n,gStar (16+n.depth),sep (16+n.depth),oodPoint (16+n.depth),oodAnswer (16+n.depth)⟩

def Subject.good (n : Subject) (d : Verifier.Digest) (h : List Ev) :=
  ∃ q g, n.winner h = some q ∧ stackOf n n.depth q = some g ∧ InnerRelation.PhysicalGood n (innerBytes d) g

end MldsaGkr.Verifier
