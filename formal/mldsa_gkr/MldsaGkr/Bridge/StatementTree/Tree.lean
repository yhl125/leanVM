import MldsaGkr.Bridge.StatementTree.Encoding

namespace MldsaGkr.Bridge.StatementTree

structure Count where
  val : Nat
  positive : 1 ≤ val
  bounded : val ≤ 4096

/-- The physical layout depends only on the count. -/
structure Shape where
  val : Nat

instance : Coe Count Shape := ⟨fun n => ⟨n.val⟩⟩

abbrev Shape.size (n : Shape) := max 16 n.val.nextPowerOfTwo
abbrev Shape.depth (n : Shape) := n.size.log2

theorem Shape.pow_depth (n : Shape) : 2^n.depth = n.size := by
  have h : n.size.isPowerOfTwo := by
    unfold Shape.size
    cases Nat.le_total 16 n.val.nextPowerOfTwo with
    | inl h => rw [Nat.max_eq_right h]; exact Nat.isPowerOfTwo_nextPowerOfTwo _
    | inr h => rw [Nat.max_eq_left h]; exact ⟨4, rfl⟩
  obtain ⟨k, hk⟩ := h
  simp [Shape.depth, hk, Nat.log2_two_pow]

theorem Shape.count_le (n : Shape) : n.val ≤ n.size :=
  Nat.le_trans (Nat.le_nextPowerOfTwo _) (Nat.le_max_right ..)

abbrev Count.size (n : Count) := max 16 n.val.nextPowerOfTwo
abbrev Count.depth (n : Count) := n.size.log2

/-- At height k the subtree covers [base, base + 2^k). -/
def image (H : Hash) (leaves : Nat → Wire) : Nat → Nat → Wire
  | 0, base => leaves base
  | k+1, base => node (H (image H leaves k base)) (H (image H leaves k (base + 2^k)))

def top (H : Hash) (n : Shape) (leaves : Nat → Wire) : Wire :=
  header n.val n.depth (H (image H leaves n.depth 0))

/-- Preimages in root-to-leaf order for the specified absolute position. -/
def path (H : Hash) (leaves : Nat → Wire) (i : Nat) : Nat → Nat → List Wire
  | 0, base => [leaves base]
  | k+1, base =>
    let mid := base + 2^k
    image H leaves (k+1) base :: path H leaves i k (if i < mid then base else mid)

def statementPath (H : Hash) (n : Shape) (leaves : Nat → Wire) (i : Nat) :=
  top H n leaves :: path H leaves i n.depth 0

def firstDifference : List Wire → List Wire → Option (Wire × Wire)
  | x :: xs, y :: ys => if x = y then firstDifference xs ys else some (x, y)
  | _, _ => none

def CollisionOn (H : Hash) (xs ys : List Wire) : Prop :=
  ∃ x y, firstDifference xs ys = some (x, y) ∧ x ≠ y ∧ H x = H y

private theorem collision_here {H : Hash} {x y : Wire} {xs ys : List Wire}
    (hne : x ≠ y) (he : H x = H y) : CollisionOn H (x :: xs) (y :: ys) :=
  ⟨x, y, by simp [firstDifference, hne], hne, he⟩

private theorem collision_below {H : Hash} {x y : Wire} {xs ys : List Wire}
    (he : x = y) (h : CollisionOn H xs ys) : CollisionOn H (x :: xs) (y :: ys) := by
  simpa only [CollisionOn, firstDifference, ite_eq_left he] using h

private theorem path_collision {H : Hash} {a b : Nat → Wire} {i : Nat} (diff : a i ≠ b i)
    (k base : Nat) (lo : base ≤ i) (hi : i < base + 2^k)
    (he : H (image H a k base) = H (image H b k base)) :
    CollisionOn H (path H a i k base) (path H b i k base) := by
  induction k generalizing base with
  | zero =>
    have : i = base := by simp at hi; lia
    subst i
    exact collision_here diff he
  | succ k ih =>
    by_cases eq : image H a (k+1) base = image H b (k+1) base
    · apply collision_below eq
      obtain ⟨left, right⟩ := node_inj eq
      simp only [Nat.pow_succ] at hi
      split
      · exact ih base lo (by assumption) left
      · exact ih _ (by lia) (by lia) right
    · exact collision_here eq he

def leaves (n : Shape) (rows : Nat → Record) (i : Nat) : Wire :=
  leaf (decide (i < n.val)) i (rows i)

def digest (H : Hash) (n : Shape) (rows : Nat → Record) : Digest :=
  H (top H n (leaves n rows))

theorem compare_trees_bound (H : Hash) (n m : Shape) (hn : n.size ≤ 2^24) (hm : m.size ≤ 2^24) (a b : Nat → Record)
    (he : digest H n a = digest H m b) :
    (n = m ∧ ∀ i < n.size, a i = b i) ∨
    ∃ i, i < n.size ∧ i < m.size ∧ CollisionOn H
      (statementPath H n (leaves n a) i) (statementPath H m (leaves m b) i) := by
  by_cases hh : top H n (leaves n a) = top H m (leaves m b)
  · obtain ⟨countEq, rootEq⟩ := header_inj (by have := n.count_le; lia)
        (by have := m.count_le; lia) hh
    have : n = m := by cases n; cases m; congr
    subst m
    by_cases same : ∀ i < n.size, a i = b i
    · exact Or.inl ⟨rfl, same⟩
    · obtain ⟨i, h⟩ := Classical.not_forall.mp same
      obtain ⟨hi, diff⟩ := Classical.not_imp.mp h
      have bound : i < 2^32 := by lia
      have ld : leaves n a i ≠ leaves n b i :=
        fun h => diff (leaf_inj bound bound h).2.2
      exact Or.inr ⟨i, hi, hi, collision_below hh
        (path_collision ld _ 0 (Nat.zero_le _) (by simpa [n.pow_depth] using hi) rootEq)⟩
  · have pos (v : Shape) : 0 < v.size := by unfold Shape.size; lia
    exact Or.inr ⟨0, pos n, pos m, collision_here hh he⟩

end MldsaGkr.Bridge.StatementTree
