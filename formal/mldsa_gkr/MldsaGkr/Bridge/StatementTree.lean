import MldsaGkr.Bridge.Records
import MldsaGkr.Bridge.StatementTree.Dummy
import MldsaGkr.Bridge.StatementTree.Keccak
import MldsaGkr.Bridge.StatementTree.Tree

namespace MldsaGkr.Bridge.StatementTree
open Records

private def fixed {k : Nat} (b : ByteArray) (h : b.size = k) : BytesN k := ⟨b.data, h⟩

def decoded (n : Shape) (g : Stack n.size) (i : Fin n.size) : Record where
  pk := fixed (readField g i .pk) (raw_lengths g i).1
  msg := fixed (readField g i .msg) (raw_lengths g i).2.1
  sigPrefix := fixed ((readField g i .sig).extract 0 32) (by
    rw [ByteArray.size_extract, (raw_lengths g i).2.2]; decide)

def decodedRows (n : Shape) (g : Stack n.size) (i : Nat) : Record :=
  if h : i < n.size then decoded n g ⟨i, h⟩ else dummy

def verifierRows (n : Shape) (publicRows : Fin n.val → Record) (i : Nat) : Record :=
  if h : i < n.val then publicRows ⟨i, h⟩ else dummy

theorem decoded_leaves (n : Shape) (g : Stack n.size) (i : Fin n.size) :
    leaves n (decodedRows n g) i.val =
      (leafTag (decide (i.val < n.val))).toArray ++ (le32 i.val).toArray ++
      (readField g i .pk).data ++ (readField g i .msg).data ++
      ((readField g i .sig).extract 0 32).data := by
  simp only [leaves, decodedRows, dite_eq_left i.isLt, leaf, Vector.toArray_append, decoded, fixed]

theorem equal_or_collision_bound (n m : Shape) (hn : n.size ≤ 2^24) (hm : m.size ≤ 2^24) (g : Stack n.size) (publicRows : Fin m.val → Record)
    (he : digest keccak256 n (decodedRows n g) = digest keccak256 m (verifierRows m publicRows)) :
    (n = m ∧ ∀ i : Fin n.size, decoded n g i = verifierRows m publicRows i.val) ∨
    ∃ i, i < n.size ∧ i < m.size ∧ CollisionOn keccak256
      (statementPath keccak256 n (leaves n (decodedRows n g)) i)
      (statementPath keccak256 m (leaves m (verifierRows m publicRows)) i) := by
  rcases compare_trees_bound _ _ _ hn hm _ _ he with ⟨hc, allRows⟩ | coll
  · exact Or.inl ⟨hc, fun i => by simpa [decodedRows, i.isLt] using allRows i.val i.isLt⟩
  · exact Or.inr coll

end MldsaGkr.Bridge.StatementTree
