import MldsaGkr.Bridge.Sets.Padding
import MldsaGkr.Bridge.Sets.Stack
import MldsaGkr.Bridge.StatementTree.Tree
import MldsaGkr.Bridge.StatementTree.Keccak
import MldsaGkr.Schedule

namespace MldsaGkr.Bridge.Sets
open MLDSA.Spec Rows.Parametric
open StatementTree (Shape BytesN Wire Digest le32 keccak256 CollisionOn firstDifference)

set_option maxRecDepth 4096 in
set_option genSizeOf false in
set_option genInjectivity false in
structure Record (p : Params) where
  pk : BytesN p.pkBytes
  msg : BytesN 32
  sigPrefix : BytesN p.challengeBytes

variable (p : Params)
def padBytes : Wire := if p.k = 6 then padding65.toArray else padding87.toArray

theorem pad_size (hp : Wide p) : (padBytes p).size = p.pkBytes+32+p.sigBytes := by
  rcases hp with rfl|rfl
  · rw [padBytes, ite_eq_left (by decide), Vector.size_toArray]
    rfl
  · rw [padBytes, ite_eq_right (by decide), Vector.size_toArray]
    rfl

def padSignature : Bytes := ⟨Array.ofFn fun i : Fin p.sigBytes => (padBytes p)[p.pkBytes+32+i.val]!⟩

theorem pad_length : (padSignature p).size = p.sigBytes := by simp [padSignature,ByteArray.size]

def padding : Record p where
  pk := Vector.ofFn fun i => (padBytes p)[i.val]!
  msg := Vector.ofFn fun i => (padBytes p)[p.pkBytes+i.val]!
  sigPrefix := ⟨((padSignature p).extract 0 p.challengeBytes).data,by
    change ((padSignature p).extract 0 p.challengeBytes).size = _
    rw [ByteArray.size_extract,pad_length,Params.sigBytes,Params.endpointOffset,Params.hintOffset]
    omega⟩

def decoded (v : View) : Record p where
  pk := ⟨(pk p v).data,(lengths p v).1⟩
  msg := ⟨(message p v).data,(lengths p v).2.1⟩
  sigPrefix := ⟨(ct p v).data,(lengths p v).2.2.2.2.1⟩

def leafTag (real : Bool) : BytesN 12 :=
  if p.k = 6 then
    if real then ⟨"dsa65/leaf/r".toUTF8.data,by decide⟩ else ⟨"dsa65/leaf/p".toUTF8.data,by decide⟩
  else
    if real then ⟨"dsa87/leaf/r".toUTF8.data,by decide⟩ else ⟨"dsa87/leaf/p".toUTF8.data,by decide⟩

def leaf (real : Bool) (i : Nat) (r : Record p) : Wire :=
  (leafTag p real ++ le32 i ++ r.pk ++ r.msg ++ r.sigPrefix).toArray

def node (l r : Digest) : Wire :=
  (if p.k = 6 then "dsa65/node/v1" else "dsa87/node/v1").toUTF8.data ++
    Array.replicate 3 0 ++ (l ++ r).toArray

def header (n : Nat) (root : Digest) : Wire :=
  (if p.k = 6 then "dsa65/stmt/v1" else "dsa87/stmt/v1").toUTF8.data ++
    Array.replicate 3 0 ++ (le32 n ++ le32 (depth n) ++ le32 1 ++ le32 0 ++ root).toArray

theorem leaf_inj {a b : Record p} {real : Bool} {i : Nat} (he : leaf p real i a = leaf p real i b) :
    a = b := by
  have hv : leafTag p real ++ le32 i ++ a.pk ++ a.msg ++ a.sigPrefix =
      leafTag p real ++ le32 i ++ b.pk ++ b.msg ++ b.sigPrefix := Vector.toArray_inj.mp he
  obtain ⟨hv,hs⟩ := Vector.append_inj hv
  obtain ⟨hv,hm⟩ := Vector.append_inj hv
  obtain ⟨_,hk⟩ := Vector.append_inj hv
  cases a; cases b; congr

theorem node_inj {a b c d : Digest} (eq : node p a b = node p c d) : a = c ∧ b = d :=
  Vector.append_inj (Vector.toArray_inj.mp (Array.append_inj eq rfl).2)

theorem header_inj {n : Nat} {a b : Digest} (eq : header p n a = header p n b) : a = b :=
  (Vector.append_inj (Vector.toArray_inj.mp (Array.append_inj eq rfl).2)).2

def image (leaves : Nat → Wire) : Nat → Nat → Wire
  | 0, base => leaves base
  | k+1, base => node p (keccak256 (image leaves k base)) (keccak256 (image leaves k (base+2^k)))

def path (leaves : Nat → Wire) (i : Nat) : Nat → Nat → List Wire
  | 0, base => [leaves base]
  | k+1, base =>
    let mid := base+2^k
    image p leaves (k+1) base :: path leaves i k (if i < mid then base else mid)

variable (n : Nat)
def leaves (rows : Nat → Record p) (i : Nat) := leaf p (decide (i < n)) i (rows i)
def top (a : Nat → Wire) := header p n (keccak256 (image p a (depth n) 0))
def digest (rows : Nat → Record p) := keccak256 (top p n (leaves p n rows))
def statementPath (a : Nat → Wire) (i : Nat) := top p n a :: path p a i (depth n) 0

private theorem below {x y : Wire} {xs ys : List Wire} (he : x = y) (h : CollisionOn keccak256 xs ys) :
    CollisionOn keccak256 (x::xs) (y::ys) := by
  simpa only [CollisionOn,firstDifference,ite_eq_left he] using h

private theorem here {x y : Wire} {xs ys : List Wire} (ne : x ≠ y) (he : keccak256 x = keccak256 y) :
    CollisionOn keccak256 (x::xs) (y::ys) :=
  ⟨x,y,by simp [firstDifference,ne],ne,he⟩

theorem path_collision {a b : Nat → Wire} {i : Nat} (diff : a i ≠ b i)
    (k base : Nat) (lo : base ≤ i) (hi : i < base+2^k)
    (he : keccak256 (image p a k base) = keccak256 (image p b k base)) :
    CollisionOn keccak256 (path p a i k base) (path p b i k base) := by
  induction k generalizing base with
  | zero =>
    have : i = base := by simp at hi; omega
    subst i
    exact here diff he
  | succ k ih =>
    by_cases eq : image p a (k+1) base = image p b (k+1) base
    · apply below eq
      obtain ⟨left,right⟩ := node_inj p eq
      rw [Nat.pow_succ] at hi
      split
      · exact ih base lo (by assumption) left
      · exact ih _ (by omega) (by omega) right
    · exact here eq he

theorem compare {a b : Nat → Record p} (eq : digest p n a = digest p n b) :
    (∀ i < 2^depth n, a i = b i) ∨
    ∃ i, i < 2^depth n ∧ CollisionOn keccak256
      (statementPath p n (leaves p n a) i) (statementPath p n (leaves p n b) i) := by
  by_cases same : ∀ i < 2^depth n, a i = b i
  · exact .inl same
  obtain ⟨i,h⟩ := Classical.not_forall.mp same
  obtain ⟨hi,diff⟩ := Classical.not_imp.mp h
  refine .inr ⟨i,hi,?_⟩
  by_cases headerEq : top p n (leaves p n a) = top p n (leaves p n b)
  · apply below headerEq
    exact path_collision p (fun h => diff (leaf_inj p h)) _ _ (Nat.zero_le _) (by simpa using hi)
      (header_inj p headerEq)
  · exact here headerEq eq

end MldsaGkr.Bridge.Sets
