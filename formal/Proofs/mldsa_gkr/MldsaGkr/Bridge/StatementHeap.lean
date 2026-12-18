import MldsaGkr.Bridge.StatementHeap.Heads
import MldsaGkr.Bridge.StatementTree
import MldsaGkr.Bridge.SignatureHash.Wiring

namespace MldsaGkr.Bridge.StatementHeap
open StatementTree MldsaGkr.PermutationSpec.Semantics MldsaGkr.PermutationSpec.Protocol.KeccakGkr

variable (n : Shape) (g : Records.Stack n.size)

/-- Extend bounded physical stack for word-addressed reads. -/
def stackWord (a : Nat) : UInt64 :=
  if h : a < n.size * 65536 then ⟨g ⟨a,h⟩⟩ else 0

private def position (i : Nat) : Fin (2^n.depth) :=
  ⟨i % 2^n.depth, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem position_on_heap (i : Nat) (hi : i < n.size) : (position n i).val = i := by
  simp [position, n.pow_depth, Nat.mod_eq_of_lt hi]

def termState (i e : Nat) := SignatureHash.terminal (stackWord n g) (position n i) e

def segment (i : Nat) (half : Fin 2) :=
  Permutation.committedState (stackWord n g) (position n i) ⟨SignatureHash.slot 31, by decide⟩ half

def childWords (c l : Nat) : UInt64 :=
  if c < n.size then (termState n g c 21)[l]! else (termState n g (c-n.size) 20)[l]!

def headWord (i l : Nat) : UInt64 :=
  if i = 0 then blockWord 8 (headerWord n (fun j => (termState n g 1 21)[j]!)) l
  else blockWord 10 (nodeWord (childWords n g (2*i)) (childWords n g (2*i+1))) l

/-- Pointwise equations at g=31 on the same stack as the decoded records. -/
structure Wiring (out : Fin n.size → KeccakState) : Prop where
  head : ∀ (i : Fin n.size) (l : Fin 25), (segment n g i.val 0)[l.val] = headWord n g i.val l.val
  first : ∀ i : Fin n.size, segment n g i.val 1 = roundsFrom 0 12 (segment n g i.val 0)
  second : ∀ i : Fin n.size, out i = roundsFrom 12 12 (segment n g i.val 1)
  terminal : ∀ i : Fin n.size, out i = termState n g i.val 21

/-- The four public little-endian word equalities at position zero. -/
def DigestLane (D : Digest) : Prop := ∀ l : Fin 4,
  (termState n g 0 21)[l.val]! = packLE (fun j => D[8*l.val+j]!)

def LeafInterface : Prop := ∀ i : Fin n.size,
  digestBytes (fun l => (termState n g i.val 20)[l]!) =
    keccak256 (leaves n (decodedRows n g) i.val)

variable {out : Fin n.size → KeccakState}

private theorem committed_block (wire : Wiring n g out) (i : Fin n.size) :
    termState n g i.val 21 = keccakF1600 (Vector.ofFn fun l => headWord n g i.val l.val) := by
  have head : segment n g i.val 0 = Vector.ofFn fun l => headWord n g i.val l.val :=
    Vector.ext fun l hl => by simpa only [Vector.getElem_ofFn] using wire.head i ⟨l,hl⟩
  rw [← head, ← wire.terminal i, wire.second i, wire.first i]
  change ((MldsaGkr.PermutationSpec.Parameters.keccakRC.drop 12).take 12).foldl Keccak.round
    (((MldsaGkr.PermutationSpec.Parameters.keccakRC.drop 0).take 12).foldl Keccak.round _) = _
  rw [← List.foldl_append]
  rfl

attribute [local irreducible] keccakF1600 keccak256 termState

private theorem node_source (i : Nat) (hi : i < n.size) :
    childWords n g i = fun l => (termState n g i 21)[l]! := by
  funext l; simp only [childWords, ite_eq_left hi]

private theorem leaf_source (i : Nat) :
    childWords n g (n.size+i) = fun l => (termState n g i 20)[l]! := by
  funext l
  simp [childWords, show ¬ n.size+i < n.size by lia]

private theorem internal_hash (wire : Wiring n g out) (i : Nat) (pos : 0 < i) (hi : i < n.size) :
    digestBytes (childWords n g i) = keccak256
      (node (digestBytes (childWords n g (2*i))) (digestBytes (childWords n g (2*i+1)))) := by
  have h := committed_block n g wire ⟨i,hi⟩
  simp only [headWord, ite_eq_right (Nat.ne_of_gt pos)] at h
  rw [node_source n g i hi, node_hash, h]

/-- At a level of width w, heap cell w+j covers the leaves starting at j·2^k. -/
private theorem subtree (wire : Wiring n g out) (leafEq : LeafInterface n g)
    (k w j : Nat) (shape : w*2^k = n.size) (hj : j < w) :
    digestBytes (childWords n g (w+j)) =
      keccak256 (image keccak256 (leaves n (decodedRows n g)) k (j*2^k)) := by
  induction k generalizing w j with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at shape ⊢
    subst w
    rw [leaf_source, image]
    exact leafEq ⟨j,hj⟩
  | succ k ih =>
    have next : (2*w)*2^k = n.size := by simpa [Nat.pow_succ, Nat.mul_left_comm,
      Nat.mul_assoc, Nat.mul_comm] using shape
    have width : 2*w ≤ n.size := by
      rw [← next]
      exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [internal_hash n g wire (w+j) (by lia) (by lia), image]
    have left := ih (2*w) (2*j) next (by lia)
    have right := ih (2*w) (2*j+1) next (by lia)
    have base : 2*j*2^k = j*2^(k+1) := by rw [Nat.pow_succ]; ac_rfl
    rw [base] at left
    rw [Nat.add_mul, Nat.one_mul, base] at right
    rw [show 2*(w+j)+1 = 2*w+(2*j+1) by lia, show 2*(w+j) = 2*w+2*j by lia,
      left, right]

theorem committed_statement_digest (cap : n.size ≤ 2^24) (D : Digest) (out : Fin n.size → KeccakState)
    (wire : Wiring n g out) (leafEq : LeafInterface n g) (publicWords : DigestLane n g D) :
    D = digest keccak256 n (decodedRows n g) := by
  have positive : 1 < n.size := by unfold Shape.size; lia
  have root := subtree n g wire leafEq n.depth 1 0 (by simpa using n.pow_depth) (by decide)
  simp only [Nat.add_zero, Nat.zero_mul, node_source n g 1 positive] at root
  have head := committed_block n g wire ⟨0,by lia⟩
  simp only [headWord, ite_true] at head
  have hd : D = digestBytes (fun l => (termState n g 0 21)[l]!) := by
    apply Vector.ext
    intro i hi
    let l : Fin 4 := ⟨i/8,by lia⟩
    simp only [digestBytes, Vector.getElem_ofFn]
    rw [publicWords l, byte_pack _ _ (Nat.mod_lt _ (by decide)),
      show 8*l.val+i%8 = i by dsimp [l]; lia, getElem!_pos D i hi]
  unfold digest top
  rw [← root, header_hash n cap, hd, head]

end MldsaGkr.Bridge.StatementHeap
