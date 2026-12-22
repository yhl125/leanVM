import MldsaGkr.Relation
import MldsaGkr.Commitments

namespace MldsaGkr.Prover
open Bridge Bridge.Records Bridge.ConstraintWiring

-- The independent input builder can use its own names for these transparent types.
namespace Root
abbrev WordStack (n : Nat) := Stack (2 ^ depth n)
abbrev D32 := MldsaGkr.Bridge.StatementTree.Digest
end Root
open Root

def canonical (n : Nat) (g : WordStack n) : WordStack n :=
  fun i => if i.val < packedWords * 2 ^ depth n then g i else 0

/-- Agreement in physical order, including every bit of the last packed word. -/
def PackedEq {P : Nat} (g a : Stack P) : Prop :=
  ∀ x, x.val < packedWords * P → g x = a x

theorem canonical_eq (n : Nat) (g : WordStack n) : PackedEq (canonical n g) g :=
  fun _ h => ite_eq_left h

theorem interleaved_lt {P : Nat} (i : Fin P) (w : Nat) (hw : w < packedWords) :
    i.val + P*w < packedWords * P := by
  rw [Nat.mul_comm packedWords]
  exact lt_of_lt_of_le (b := P*(w+1)) (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left P hw)

theorem columnOffset_lt (t : Table) (r c : Nat) (hr : r < t.height)
    (hc : c < t.primary + t.gates) : columnOffset t r c < 2753663 := by
  cases t <;> simp only [columnOffset, Table.height, Table.primary, Table.gates, Table.base] at *
    <;> (try split_ifs) <;> omega

namespace PackedEq
variable {P : Nat} {g a : Stack P} (h : PackedEq g a)
include h

theorem reindex {Q : Nat} (e : Q = P) :
    PackedEq (BatchConclusion.reindex e g) (BatchConclusion.reindex e a) := by
  subst Q
  exact h

theorem word_eq (i : Fin P) (w : Nat) (hw : w < packedWords) :
    MatrixBinding.wordView g (i.val + P*w) = MatrixBinding.wordView a (i.val + P*w) := by
  unfold MatrixBinding.wordView
  split
  · rw [h _ (interleaved_lt i w hw)]
  · rfl

theorem plane_eq (i : Fin P) (b : Nat) (hb : b < 2753663) :
    MatrixRows.plane g i b = MatrixRows.plane a i b := by
  unfold MatrixRows.plane MatrixRows.localWord
  split
  · rw [h _ (interleaved_lt i (b/64) (by change _ < 43026; omega))]
  · rfl

theorem address_eq (i : Fin P) (f : Records.Field) (b : Fin (8*f.bytes)) :
    g (Records.address i f b) = a (Records.address i f b) := by
  apply h
  apply interleaved_lt i ((f.base + b.val)/64)
  have hb := b.isLt
  change _ < 43026
  cases f <;> simp only [Field.base, Field.bytes] at * <;> omega

theorem field_eq (i : Fin P) (f : Records.Field) :
    readField g i f = readField a i f := by
  have e : sourceByte g i f = sourceByte a i f := by
    funext j
    simp only [sourceByte, h.address_eq]
  rw [readField, readField, e]

theorem column_eq (i : Fin P) (t : Table) (r c : Nat)
    (hr : r < t.height) (hc : c < t.primary + t.gates) :
    column g i t r c = column a i t r c :=
  h.plane_eq i _ (columnOffset_lt t r c hr hc)

end PackedEq
end MldsaGkr.Prover
