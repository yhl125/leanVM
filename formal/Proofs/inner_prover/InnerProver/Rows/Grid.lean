import LeanVM.Prover.Mle
import MldsaGkr.Proof.Protocol.RowScalars

namespace MldsaGkr.Prover.Rows
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.KeccakGkr Finset
open Bridge.Records Bridge.ConstraintWiring Reduction RowConstraints
open MldsaGkr.Verifier (tableData)
open Proof.Protocol

local macro "publicRow" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.rowPublic))

/-- Unbound coordinates of a short table. The intervening pad bits affect the
selector, but every copy of a column has identical data. -/
def project {α : Type} (t : Table) (d : Nat) (ys : List α) : List α :=
  ys.take (rho t - d) ++ ys.drop (14 - d)

def live (t : Table) (d : Nat) : Bool := decide (d < rho t ∨ 14 ≤ d)

theorem project_cons {α : Type} (t : Table) (d : Nat) (y : α) (ys : List α) :
    project t d (y::ys) =
      if live t d then y :: project t (d+1) ys else project t (d+1) ys := by
  have := rho_le t
  unfold project live
  rcases lt_or_ge d (rho t) with a | a
  · rw [show rho t - d = rho t - (d+1) + 1 by omega,
        show 14 - d = 14 - (d+1) + 1 by omega]
    simp [a]
  · rw [Nat.sub_eq_zero_of_le a, Nat.sub_eq_zero_of_le (show rho t ≤ d+1 by omega)]
    rcases lt_or_ge d 14 with b | b
    · rw [show 14 - d = 14 - (d+1) + 1 by omega]
      simp [Nat.not_lt.mpr a, Nat.not_le.mpr b]
    · simp [b, Nat.sub_eq_zero_of_le b, Nat.sub_eq_zero_of_le (show 14 ≤ d+1 by omega)]

abbrev Grid := List (List (Array E))

def block (s : Grid) (t : Table) : List (Array E) :=
  s.getD (Verifier.tables.idxOf t) []

theorem block_map (f : Table → List (Array E)) (t : Table) :
    block (Verifier.tables.map f) t = f t := by cases t <;> rfl

private def planeArray {p : Nat} (t : Table) (f : Fin (2^p) → Nat → E) : Array E :=
  let n := 2 ^ rho t
  Array.ofFn (n := n * 2^p) fun j =>
    f ⟨j.val / n, (Nat.div_lt_iff_lt_mul (by unfold n; positivity)).mpr
      (j.isLt.trans_eq (Nat.mul_comm n _))⟩ (j.val % n)

private def cell {p : Nat} (g : Stack (2^p)) (t : Table) (k : Nat) (i : Fin (2^p)) (u : Nat) : E :=
  if column g i t u k then 1 else 0

/-- Row first, then position. Include the views and the public inputs in each block. -/
def start {p : Nat} (g : Stack (2^p)) : Grid :=
  Verifier.tables.map fun t =>
    (List.range (tableData t).columns).map (fun k => planeArray t (cell g t k)) ++
    (List.range (publicRow t 0).length).map fun k =>
      planeArray (p := p) t (fun _ u => (publicRow t u).getD k 0)

def advance (s : Grid) (d : Nat) (x : E) : Grid :=
  Verifier.tables.map fun t =>
    if live t d then (block s t).map (foldPairsA x) else block s t

noncomputable def wires {p : Nat} (g : Stack (2^p)) (r : List E) (t : Table) : List E :=
  (List.range (tableData t).columns).map fun k =>
    compactEval (r.take (rho t)) (r.drop 14) (cell g t k)

theorem widths (t : Table) :
    (tableData t).views ≤ (tableData t).columns ∧ (tableData t).columns = t.primary+t.gates := by
  cases t <;> decide

theorem wires_length {p : Nat} (g : Stack (2^p)) (r : List E) (t : Table) :
    (wires g r t).length = (tableData t).columns := by simp [wires]

theorem wires_ok {p : Nat} (g : Stack (2^p)) (pr : Prior E p) (r : List E)
    (hr : r.length = dim p) : columnOK pr g r (wires g r) := by
  intro t
  refine ⟨wires_length .., fun k hk => ?_⟩
  have lim : k < (wires g r t).length := by rw [wires_length, (widths t).2]; exact hk
  rw [List.getD_eq_getElem _ _ lim, rowEval, wire_column g pr t k r hr]
  simp only [wires, List.getElem_map, List.getElem_range, hk, ite_true]
  rfl

/-- Keep both the cardinality and the meaning of every remaining array, at any
completion of the prefix, including unused pad coordinates and zero challenges. -/
def Valid {p : Nat} (g : Stack (2^p)) (xs : List E) (s : Grid) : Prop :=
  ∀ (t : Table) (ys : List E), xs.length + ys.length = dim p →
    let zs := project t xs.length ys
    (∀ a ∈ block s t, a.size = 2^zs.length) ∧
    (block s t).map (fun a => mleA a zs) =
      wires g (xs++ys) t ++ publicCols t ((xs++ys).take (rho t))

private theorem plane_eval {p : Nat} (t : Table) (f : Fin (2^p) → Nat → E)
    (x y : List E) (hx : x.length = rho t) (hy : y.length = p) :
    mleA (planeArray t f) (x ++ y) = compactEval x y f := by
  have sz : (planeArray t f).toList.length = 2 ^ (x++y).length := by
    simp [planeArray, pow_add, hx, hy]
  rw [mleA_eq, multilinearEval_eq _ _ sz, List.length_append, pow_add, hy, mul_comm,
    sum_range_mul, compactEval]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have div : (2^x.length*i.val+j)/2^x.length = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hj', zero_add]
  have md : (2^x.length*i.val+j)%2^x.length = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj']
  rw [eqAt_append, div, eqAt_mod x, md, mul_comm (eqAt x j), mul_assoc]
  have lt : 2^x.length*i.val+j < (planeArray t f).toList.length := by
    rw [sz, List.length_append, pow_add, hy]
    exact (Nat.add_lt_add_left hj' _).trans_le (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ i.isLt)
  rw [List.getD_eq_getElem _ _ lt]
  rw [hx] at div md
  simp only [planeArray, Array.toList_ofFn, List.getElem_ofFn, hx, div, md]

private theorem pub_eval {p : Nat} (t : Table) (x y : List E) (hx : x.length = rho t)
    (hy : y.length = p) :
    ((List.range (publicRow t 0).length).map fun k =>
      mleA (planeArray (p := p) t (fun _ u => (publicRow t u).getD k 0)) (x++y)) =
        publicCols t x := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, public_length]
  · intro k hk hz
    rw [List.getElem_map, List.getElem_range, plane_eval t _ x y hx hy,
      ← List.getD_eq_getElem _ 0 hz, public_get _ _ _ (by rwa [public_length] at hz)]
    have one : (∑ i : Fin (2^p), eqAt y i.val) = 1 := by
      rw [Fin.sum_univ_eq_sum_range, ← hy, sum_eqAt]
    rw [compactEval, ← sum_mul, one, one_mul]

theorem start_valid {p : Nat} (g : Stack (2^p)) : Valid g [] (start g) := by
  intro t r hr
  simp only [List.length_nil, Nat.zero_add] at hr
  have hx : (r.take (rho t)).length = rho t := by
    rw [List.length_take, hr, min_eq_left (by have := rho_le t; unfold dim; omega)]
  have hy : (r.drop 14).length = p := by simp [hr, dim]
  simp only [start, block_map, project, List.length_nil, Nat.sub_zero, List.nil_append]
  constructor
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha <;>
      simp [planeArray, hx, hy, pow_add]
  · simp only [List.map_append, List.map_map, Function.comp_def, wires]
    rw [pub_eval t _ _ hx hy]
    simp only [plane_eval t _ _ _ hx hy]

theorem advance_valid {p : Nat} {g : Stack (2^p)} {xs : List E} {s : Grid}
    (h : Valid g xs s) (x : E) : Valid g (xs++[x]) (advance s xs.length x) := by
  intro t ys len
  have ih := h t (x::ys) (by simp at len ⊢; omega)
  simp only [advance, block_map, List.length_append, List.length_singleton, List.append_assoc,
    List.cons_append, List.nil_append, project_cons] at ih ⊢
  cases e : live t xs.length <;> simp only [e, ite_true, Bool.false_eq_true, ite_false] at ih ⊢
  · exact ih
  · constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
      rw [foldPairsA, Array.size_ofFn, ih.1 b hb, List.length_cons, pow_succ]
      omega
    · rw [List.map_map]
      exact ih.2

end MldsaGkr.Prover.Rows
