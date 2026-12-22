import InnerProver.Rows.Grid

namespace MldsaGkr.Prover.Rows
open LeanVM.Parameters LeanVM.Prover
open MldsaGkr.Verifier (tableData)
open Bridge.Records Bridge.ConstraintWiring Reduction RowConstraints Proof.Protocol

def cubePoint (ys : List Bool) : List E :=
  ys.map fun b => if b then 1 else 0

private def index : List Bool → Nat
  | [] => 0
  | b::bs => 2 * index bs + if b then 1 else 0

private theorem index_lt (ys : List Bool) : index ys < 2^ys.length := by
  induction ys with
  | nil => decide
  | cons b bs ih =>
    rw [index, List.length_cons, pow_succ]
    split <;> omega

private theorem on_cube (a : Array E) (ys : List Bool) (h : a.size = 2^ys.length) :
    mleA a (cubePoint ys) = a.getD (index ys) 0 := by
  induction ys generalizing a with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, pow_succ] at h
    change mleA (foldPairsA (if b then 1 else 0) a) (cubePoint bs) = _
    have size : a.size / 2 = 2^bs.length := by omega
    rw [ih _ (by rw [foldPairsA, Array.size_ofFn, size]), getD_foldPairsA _ _ (size.symm ▸ index_lt bs)]
    cases b <;> simp [index, CharTwo.add_self_eq_zero]

private def line (x : E) (a : Array E) (j : Nat) : E :=
  let l := a.getD (2*j) 0
  let h := a.getD (2*j+1) 0
  if x = 0 then l else if x = 1 then h else l + (l + h) * x

private theorem on_line (a : Array E) (x : E) (bs : List Bool) (h : a.size = 2^(bs.length+1)) :
    mleA a (x :: cubePoint bs) = line x a (index bs) := by
  rw [pow_succ] at h
  have size : a.size / 2 = 2^bs.length := by omega
  change mleA (foldPairsA x a) (cubePoint bs) = _
  rw [on_cube _ _ (by rw [foldPairsA, Array.size_ofFn, size]),
    getD_foldPairsA _ _ (size.symm ▸ index_lt bs), line]
  split_ifs with hx hx
  · simp [hx]
  · simp [hx, CharTwo.add_self_eq_zero]
  · ring

/-- Specialize the next variable, then read one cell per column at the Boolean
suffix. On padding coordinates the data is already constant along the line. -/
def values (s : Grid) (t : Table) (d : Nat) (x : E) (bs : List Bool) : List E :=
  let j := index (project t (d+1) bs)
  if live t d then (block s t).map (fun a => line x a j)
  else (block s t).map (fun a => a.getD j 0)

theorem values_eq {p : Nat} {g : Stack (2^p)} {xs : List E} {s : Grid} (h : Valid g xs s)
    (t : Table) (x : E) (bs : List Bool) (len : xs.length + (bs.length+1) = dim p) :
    let r := xs ++ x :: cubePoint bs
    values s t xs.length x bs = wires g r t ++ publicCols t (r.take (rho t)) := by
  obtain ⟨size, eq⟩ := h t (x :: cubePoint bs) (by simpa [cubePoint] using len)
  dsimp only
  rw [← eq, values]
  have proj : project t (xs.length+1) (cubePoint bs) =
      cubePoint (project t (xs.length+1) bs) := by
    simp only [project, cubePoint, List.map_append, List.map_take, List.map_drop]
  rw [project_cons, proj] at size ⊢
  split <;> rename_i e <;> simp only [e, ite_true] at size ⊢
  · apply List.map_congr_left
    intro a ha
    exact (on_line a x _ (by simpa [cubePoint] using size a ha)).symm
  · apply List.map_congr_left
    intro a ha
    exact (on_cube a _ (by simpa [cubePoint] using size a ha)).symm

def columns (s : Grid) (t : Table) : List E :=
  ((block s t).map (fun a => a.getD 0 0)).take (tableData t).columns

theorem columns_eq {p : Nat} {g : Stack (2^p)} {r : List E} {s : Grid}
    (h : Valid g r s) (hr : r.length = dim p) (t : Table) : columns s t = wires g r t := by
  have eq := (h t [] (by simpa using hr)).2
  simp only [List.append_nil, project, List.take_nil, List.drop_nil] at eq
  change (block s t).map (fun a => a.getD 0 0) = _ at eq
  rw [columns, eq, ← wires_length g r t, List.take_left]

end MldsaGkr.Prover.Rows
