import MldsaGkr.Contraction.Basis
import MldsaGkr.Verifier.Data

namespace MldsaGkr.Contraction

structure Cursor where
  s : Nat
  d : Nat
  deriving Repr, DecidableEq

def Cursor.advance (c : Cursor) (s d : Nat) : Cursor := ⟨c.s+s, c.d+d⟩

def tri (j : Nat) := j*(j+1)/2

theorem tri_step (j : Nat) : tri (j+1) = tri j + j + 1 := by
  unfold tri
  rw [show (j+1)*(j+1+1) = j*(j+1)+2*j+2 by ring]
  omega

theorem tri_scalars (d : Nat) : 2 * tri d = d*(d+1) := by
  induction d with
  | zero => rfl
  | succ j ih => rw [tri_step, mul_add, mul_add, ih]; ring

/-- The i-th coordinate reads the previous y or the preceding round's (i−1)-st draw. -/
def prior (base j i : Nat) :=
  base + (if i = 0 then tri j - 1 else tri (j-1) + i - 1)

def window (start len : Nat) := (List.range len).map (start + ·)

def pointAt (base j : Nat) := (List.range j).map (prior base j)

theorem previous_point (base j : Nat) :
    pointAt base (j+1) = (base + tri j + j) :: window (base + tri j) j := by
  rw [pointAt, List.range_succ_eq_map]
  simp [prior, window, tri_step, Function.comp_def, add_assoc]

structure Descent where
  start : Cursor
  old : List Nat
  deriving Repr, DecidableEq

structure Tree where
  next : Cursor
  point : List Nat
  levels : List Descent
  deriving Repr, DecidableEq

/-- Logical write-once guest stores. The empty initial pointer is never dereferenced. -/
def stored (base : Cursor) : Nat → Tree
  | 0 => ⟨base, [], []⟩
  | j+1 =>
    let t := stored base j
    let c := t.next
    ⟨c.advance (2*j+2) (j+1), (c.d+j) :: window c.d j,
      t.levels ++ [⟨c,t.point⟩]⟩

def indexed (base : Cursor) (d : Nat) : Tree :=
  let start := fun j => base.advance (2 * tri j) (tri j)
  ⟨start d, pointAt base.d d, (List.range d).map fun j => ⟨start j, pointAt base.d j⟩⟩

theorem triangular_induction (base : Cursor) (d : Nat) : stored base d = indexed base d := by
  induction d with
  | zero => rfl
  | succ j ih =>
    rw [stored, ih, indexed, indexed, previous_point, List.range_succ, List.map_append]
    simp only [Cursor.advance, tri_step, List.map_singleton]
    congr 2 <;> omega

theorem product_offsets (base : Cursor) (d : Nat) :
    (stored base d).next = base.advance (d*(d+1)) (tri d) ∧
    (stored base d).point = pointAt base.d d ∧ (stored base d).point.length = d := by
  rw [triangular_induction]
  simp [indexed, tri_scalars, pointAt]

variable {E : Type}

structure Checks (E : Type) where
  claim : E
  tests : List (E × E)

def normalize [Add E] [Mul E] (c r x m₀ m₁ : E) :=
  c + (r+x)*m₀ + (r+x*x)*m₁

theorem missing_constant [Field E] (c r x m₀ m₁ : E) :
    (c + r*(m₀+m₁)) + x*(m₀+x*m₁) = normalize c r x m₀ m₁ := by
  unfold normalize
  ring

section
variable [Add E] [Mul E]

def descend (s d : Nat → E) (c : Checks E) (l : Descent) : Checks E :=
  let m := l.start.s
  let h := l.start.d
  let v := l.old.zipIdx.foldl (fun v (r,i) =>
    normalize v (d r) (d (h+i)) (s (m+2*i)) (s (m+2*i+1))) c.claim
  let j := l.old.length
  let a := s (m+2*j)
  let b := s (m+2*j+1)
  ⟨a + d (h+j)*(a+b), c.tests ++ [(v, a*b)]⟩

def evaluateTree (s d : Nat → E) (root : E) (t : Tree) :=
  (t.next, t.point.map d, t.levels.foldl (descend s d) ⟨root,[]⟩)

theorem product_identity (s d : Nat → E) (base : Cursor) (depth : Nat) (root : E) :
    evaluateTree s d root (stored base depth) = evaluateTree s d root (indexed base depth) := by
  rw [triangular_induction]

end

def forest (tree : Cursor → Nat → Tree) (p : Nat) :=
  MldsaGkr.Verifier.Data.productRhos.foldl (fun (c,ts) ρ =>
    let t := tree c (p+ρ)
    (t.next, ts ++ [t])) ((⟨15,p+17⟩ : Cursor), ([] : List Tree))

theorem six_trees (p : Nat) : forest stored p = forest indexed p := by
  rw [show stored = indexed from funext fun c => funext (triangular_induction c)]

end MldsaGkr.Contraction
