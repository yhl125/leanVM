import MldsaGkr.Schedule
import MldsaGkr.Bridge.StatementTree.Tree

namespace MldsaGkr
open Bridge.StatementTree

/-- The only shape premise used by the physical Keccak reduction. -/
structure HeaderShape extends Shape where
  header : Hdr val toShape.depth

instance : Coe HeaderShape Shape := ⟨HeaderShape.toShape⟩

abbrev HeaderShape.size (n : HeaderShape) := n.toShape.size
abbrev HeaderShape.depth (n : HeaderShape) := n.toShape.depth
theorem HeaderShape.pow_depth (n : HeaderShape) : 2^n.depth = n.size := n.toShape.pow_depth

instance : Coe Count HeaderShape where
  coe n := ⟨n, by
    have lt : n.val < 2^32 := by have := n.bounded; lia
    have eq := Nat.shiftLeft_add_eq_or_of_lt lt n.depth
    rw [Nat.shiftLeft_eq] at eq
    change (n.val+n.depth*2^32).toUInt64 = _
    rw [Nat.add_comm,eq,Nat.or_comm]⟩

end MldsaGkr
