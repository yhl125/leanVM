import MldsaGkr.Reduction.ProductTreeStep.Round
import MldsaGkr.Reduction.ProductShift

namespace MldsaGkr.Reduction.ProductTreeStep
open MldsaGkr.Bridge Records ProductShift
namespace Physical
open PhysicalProducts

variable {E : Type*} [Field E] (embed : BitVec 64 ↪ E) {p : Nat} (g : Stack (2^p)) (β : E)

def rowLog : PhysicalProducts.Table → Nat
  | .xa => 13 | .sc => 9 | .hd => 7 | .ah => 12 | .sj => 6 | .rd => 10

private theorem size_eq (t : PhysicalProducts.Table) : t.size = 2^rowLog t := by cases t <;> rfl

/-- Position-major, row-minor order, retaining inactive rows. -/
def entries (t : PhysicalProducts.Table) :=
  (List.finRange (2^p)).flatMap fun i => (List.range t.size).map (emit g i t)

def factor (w : Option (BitVec 64)) : E := w.elim 1 (fun v => β + embed v)

def leaves (t : PhysicalProducts.Table) := (entries g t).map (factor embed β)

theorem leaves_length (t : PhysicalProducts.Table) :
    (leaves embed g β t).length = 2^(p + rowLog t) := by
  simp [leaves, entries, List.length_flatMap, pow_add, size_eq]

/-- Product of a contiguous aligned block of physical leaves at node i. -/
def node (d : Nat) (a : ProductTreeStep.Table E) (i : Nat) :=
  ((List.range (2^d)).map fun u => a (2^d * i + u)).prod

@[simp] theorem node_zero (a : ProductTreeStep.Table E) : node 0 a = a := by
  funext i
  simp [node]

theorem node_succ (d : Nat) (a : ProductTreeStep.Table E) :
    node (d+1) a = parent (node d a) := by
  funext i
  simp only [node, parent, lo, hi, pow_succ, Nat.mul_two, List.range_add, List.map_append,
    List.prod_append, List.map_map, Function.comp_def]
  congr 1 <;> congr 2 <;> funext u <;> congr 1 <;> ring

private theorem eval_entries (ws : List (Option (BitVec 64))) :
    (product embed (↑(ws.filterMap id) : Multiset _)).eval β = (ws.map (factor embed β)).prod := by
  induction ws with
  | nil => simp [product]
  | cons w ws ih =>
    cases w <;> simp_all [product, factor]

def layer (t : PhysicalProducts.Table) (d : Nat) : ProductTreeStep.Table E :=
  node d (fun i => (leaves embed g β t)[i]?.getD 1)

theorem root_eq (t : PhysicalProducts.Table) :
    layer embed g β t (p+rowLog t) 0 = (product embed (words g t)).eval β := by
  have hw : words g t = ↑((entries g t).filterMap id) := by
    simp [words, entries, List.filterMap_flatMap, List.filterMap_map]
  rw [hw, eval_entries]
  change ((List.range (2^(p+rowLog t))).map _).prod = (leaves embed g β t).prod
  congr 1
  apply List.ext_getElem
  · simp [leaves_length]
  · intro i hi hj
    simp [List.getElem?_eq_getElem hj]

def firstChildren (t : PhysicalProducts.Table) := layer embed g β t (p+rowLog t-1)

theorem first_parent (t : PhysicalProducts.Table) :
    mle [] (parent (firstChildren embed g β t)) = (product embed (words g t)).eval β := by
  have pos : 0 < p+rowLog t := by cases t <;> simp [rowLog]
  rw [← root_eq, mle_nil]
  unfold firstChildren layer
  conv_rhs => rw [show p+rowLog t = (p+rowLog t-1)+1 by lia, node_succ]

/-- The root comparison's single comparison seeds at least one false height-zero claim. -/
theorem incorrect_root [Fintype E] [DecidableEq E] (outside : β ∉ badShifts embed g)
    (roots : PhysicalProducts.Table → E)
    (pass : roots .xa * roots .sc * roots .hd = roots .ah * roots .sj * roots .rd) :
    ∃ t, roots t ≠ mle [] (parent (firstChildren embed g β t)) := by
  by_contra! allTrue
  simp only [first_parent] at allTrue
  have sides := six_products embed g
  apply outside
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  simpa only [sides.1, sides.2, Polynomial.eval_mul, ← allTrue] using pass

end Physical
end MldsaGkr.Reduction.ProductTreeStep
