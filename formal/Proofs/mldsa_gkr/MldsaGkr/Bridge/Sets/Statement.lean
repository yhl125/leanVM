import MldsaGkr.Bridge.Sets.Tree
import MldsaGkr.Bridge.Sets.Position

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec Rows.Parametric
open StatementTree (Shape Digest Wire keccak256)
open StatementLeaf (pad digestBytes)

variable (p : Params) (n : Nat)

theorem count_le : n ≤ 2^depth n := by
  have h := Shape.count_le ⟨n⟩
  rwa [← Shape.pow_depth] at h

theorem capacity : 17 + depth n ≤ 40 ↔ n ≤ 2^23 := by
  constructor
  · intro cap
    exact (count_le n).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · intro hn
    have size := Shape.pow_depth ⟨n⟩
    change 2^(depth n) = max 16 n.nextPowerOfTwo at size
    have h : 2^depth n ≤ 2^23 := by
      rw [size]
      exact Nat.max_le.mpr ⟨by decide,Nat.nextPowerOfTwo_le hn ⟨23,rfl⟩⟩
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    omega

def real (j : Fin n) : Fin (2^depth n) := j.castLE (count_le n)

def publicRows (rows : Fin n → Record p) (i : Nat) : Record p :=
  if h : i < n then rows ⟨i,h⟩ else padding p

variable (g : Stack (2^depth n))

def view (i : Nat) : View :=
  if h : i < 2^depth n then position g ⟨i,h⟩ else fun _ => 0

theorem view_at (i : Fin (2^depth n)) : view n g i.val = position g i := by
  rw [view,dite_eq_left i.isLt]

def rowsOf (i : Nat) := decoded p (view n g i)

def child (i : Nat) : Digest :=
  if i < 2^depth n then digestBytes (terminal p (view n g i) (streams p+5))
  else digestBytes (terminal p (view n g (i-2^depth n)) (streams p+4))

def heapWire (i : Nat) :=
  if i = 0 then header p n (child p n g 1)
  else node p (child p n g (2*i)) (child p n g (2*i+1))

structure Statement (d : Digest) : Prop where
  leaf : ∀ i : Fin (2^depth n), Chain p (position g i) (leafStart p) (leafCount p)
    (StatementLeaf.absorb (pad (leaves p n (rowsOf p n g) i.val)))
    (terminal p (position g i) (streams p+4))
  heap : ∀ i : Fin (2^depth n), Chain p (position g i) (nodeStart p) 1
    (StatementLeaf.absorb (pad (heapWire p n g i.val))) (terminal p (position g i) (streams p+5))
  digestLane : d = child p n g 0

theorem leaf_blocks (hp : Wide p) (rows : Nat → Record p) (i : Nat) :
    (pad (leaves p n rows i)).size / 136 = leafCount p := by
  simp only [leaves,leaf,pad,Array.size_set!,Array.size_append,Array.size_replicate,Vector.size_toArray]
  rcases hp with rfl|rfl <;> rfl

theorem heap_blocks (i : Nat) : (pad (heapWire p n g i)).size / 136 = 1 := by
  unfold heapWire
  split <;> by_cases he : p.k = 6 <;>
    simp only [header,node,pad,he,↓reduceIte,Array.size_set!,Array.size_append,Array.size_replicate,
      Vector.size_toArray] <;> rfl

variable {p n g} {d : Digest}

theorem heap_cell (hp : Wide p) (h : Statement p n g d)
    (rounds : ∀ i, Rounds p (position g i)) (i : Nat) (hi : i < 2^depth n) :
    child p n g i = keccak256 (heapWire p n g i) := by
  rw [child,ite_eq_left hi,view,dite_eq_left hi]
  exact statement_chain (h.heap ⟨i,hi⟩) (rounds _) hp le_rfl (heap_blocks p n g i)

theorem subtree (hp : Wide p) (h : Statement p n g d) (rounds : ∀ i, Rounds p (position g i))
    (k w j : Nat) (shape : w*2^k = 2^depth n) (hj : j < w) :
    child p n g (w+j) = keccak256 (image p (leaves p n (rowsOf p n g)) k (j*2^k)) := by
  induction k generalizing w j with
  | zero =>
    simp only [Nat.pow_zero,Nat.mul_one] at shape ⊢
    subst w
    rw [child,ite_eq_right (by omega : ¬2^depth n+j < 2^depth n),Nat.add_sub_cancel_left,
      view,dite_eq_left hj,image]
    exact statement_chain (h.leaf ⟨j,hj⟩) (rounds _) hp (by unfold nodeStart; omega)
      (leaf_blocks p n hp _ _)
  | succ k ih =>
    have next : (2*w)*2^k = 2^depth n := by
      simpa [Nat.pow_succ,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using shape
    have width : 2*w ≤ 2^depth n := by
      rw [← next]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [heap_cell hp h rounds (w+j) (by omega),heapWire,ite_eq_right (by omega : w+j ≠ 0),image]
    have left := ih (2*w) (2*j) next (by omega)
    have right := ih (2*w) (2*j+1) next (by omega)
    have base : 2*j*2^k = j*2^(k+1) := by rw [Nat.pow_succ]; ac_rfl
    rw [base] at left
    rw [Nat.add_mul,Nat.one_mul,base] at right
    rw [show 2*(w+j)+1 = 2*w+(2*j+1) by omega, show 2*(w+j) = 2*w+2*j by omega,left,right]

theorem statement_digest (hp : Wide p) (h : Statement p n g d) (rounds : ∀ i, Rounds p (position g i)) :
    d = digest p n (rowsOf p n g) := by
  have root := subtree hp h rounds (depth n) 1 0 (by simp) (by decide)
  simp only [Nat.zero_mul,Nat.add_zero] at root
  rw [h.digestLane,heap_cell hp h rounds _ (Nat.two_pow_pos _),heapWire,ite_eq_left rfl,root]
  rfl

structure PhysicalGood (p : Params) (n : Nat) (d : Digest) (g : Stack (2^depth n)) : Prop where
  positions : ∀ i, PositionGood p (position g i)
  products : Products p g
  statement : Statement p n g d

theorem short_matrix_prefix (hp : Wide p) (cap : 17 + depth n ≤ 40)
    (i : Fin (2^depth n)) (r : Fin p.k) (j : Fin p.l)
    (short : (RejectionPrefix.acceptedPrefix (matrixInit p (position g i) r j) 336).length < 256) :
    ¬ PhysicalGood p n d g := by
  intro good
  have bound : 2^depth n ≤ 2^24 := Nat.pow_le_pow_right (by decide) (by omega)
  have pos := good.positions i
  exact Nat.not_lt_of_le (matrix_input hp bound good.products i pos.rounds pos.sampler r j).1 short

end MldsaGkr.Bridge.Sets
