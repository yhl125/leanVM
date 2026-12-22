import InnerProver.Rows.Lines
import InnerProver.Rows.Target
import MldsaGkr.Proof.Protocol.RowAccumulator

namespace MldsaGkr.Prover.Rows
open LeanVM.Parameters
open LeanVM.Protocol.Verifier (dot eqEval)
open Bridge.Records Bridge.ConstraintWiring Reduction RowConstraints
open MldsaGkr.Verifier (tableData PointClaim)
open Proof.Protocol

-- Use the exact transition in the verifier proof of terminal_fold.
local macro "nativeStep" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.RowAccumulator `MldsaGkr.Proof.Protocol.nextAcc))

private def accumulate (r τ ws : List E) (β : E) (cs : List PointClaim) (a : E × Nat)
    (t : Table) (c pub : List E) : E × Nat :=
  let terms := programConstraints (tableData t) c pub
  let z := a.1 + rowWeight t τ r * dot (ws.drop a.2) terms
  let leaf := (sources.idxOf? t).elim 0 fun k =>
    rowPad t r * ws.getD (451+k) 0 * eqEval (cs.getD k ([],0)).1 (r.take (rho t) ++ r.drop 14) *
      programLeaf t c pub (posWord (r.drop 14)) β
  (z + leaf, a.2 + terms.length)

private def count (t : Table) : Nat :=
  let u := tableData t
  u.gates.length + u.zeros.length + u.products.length

/-- At a zero pad both weights vanish. Advance the power offset even on this branch. -/
private def step (r τ ws : List E) (β : E) (cs : List PointClaim) (v : Table → List E)
    (a : E × Nat) (t : Table) : E × Nat :=
  if 0 ∈ (r.take 14).drop (rho t) then (a.1, a.2 + count t)
  else
    let vs := v t
    let n := (tableData t).columns
    accumulate r τ ws β cs a t (vs.take n) (vs.drop n)

private theorem terms_length (t : Table) (c pub : List E) :
    (programConstraints (tableData t) c pub).length = count t := by
  let u := tableData t
  let ev := fun f => Verifier.formEval f ((c ++ pub).getD · 0)
  change ((u.gates.map (fun (j,a,b) => c.getD j 0 + ev a * ev b)) ++
    u.zeros.map ev ++ u.products.map (fun (a,b) => ev a * ev b)).length = _
  simp only [List.length_append, List.length_map]
  rfl

private theorem step_eq (r τ ws : List E) (β : E) (cs : List PointClaim)
    (v c : Table → List E)
    (hv : ∀ t, v t = c t ++ publicCols t (r.take (rho t)))
    (hc : ∀ t, (c t).length = (tableData t).columns)
    (a : E × Nat) (t : Table) :
    step r τ ws β cs v a t = nativeStep r τ ws β cs a (t,c t) := by
  change _ = accumulate r τ ws β cs a t (c t) (publicCols t (r.take (rho t)))
  unfold step
  split
  · rename_i hz
    have hp : rowPad t r = 0 := by
      rw [rowPad, LeanVM.Protocol.EndToEnd.Front.prodE_eq_prod]
      exact List.prod_eq_zero hz
    unfold accumulate
    cases e : sources.idxOf? t <;>
      simp only [rowWeight, hp, zero_mul, add_zero, Option.elim_none, Option.elim_some, terms_length]
  · simp only [hv, ← hc t, List.take_left, List.drop_left]

private theorem fold_eq (r τ ws : List E) (β : E) (cs : List PointClaim)
    (v c : Table → List E)
    (hv : ∀ t, v t = c t ++ publicCols t (r.take (rho t)))
    (hc : ∀ t, (c t).length = (tableData t).columns)
    (ts : List Table) (a : E × Nat) :
    ts.foldl (step r τ ws β cs v) a =
      (ts.zip (ts.map c)).foldl (nativeStep r τ ws β cs) a := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.zip_cons_cons, List.foldl_cons, List.foldl_cons,
      step_eq r τ ws β cs v c hv hc, ih]

/-- Evaluate the joint expression once at the prefix, trial coordinate and suffix.
Each block supplies its own folded public inputs as well as the witness columns. -/
def pointValue (τ ws : List E) (β : E) (cs : List PointClaim) (s : Grid)
    (xs : List E) (x : E) (bs : List Bool) : E :=
  let r := xs ++ x :: cubePoint bs
  (Verifier.tables.foldl (step r τ ws β cs fun t => values s t xs.length x bs) (0,0)).1

theorem pointValue_eq {p : Nat} {g : Stack (2^p)} {xs : List E} {s : Grid}
    (h : Valid g xs s) {β : E} {cs : List PointClaim} (hc : Leaves g β cs)
    {τ : List E} (hτ : τ.length = dim p) (α x : E) (bs : List Bool)
    (len : xs.length + (bs.length+1) = dim p) :
    let r := xs ++ x :: cubePoint bs
    pointValue τ (LeanVM.Protocol.Verifier.powers α 457) β cs s xs x bs =
      MvPolynomial.eval (fun i => r.getD i.val 0) (joint g β cs τ α) := by
  let r := xs ++ x :: cubePoint bs
  have hr : r.length = dim p := by simpa [r, cubePoint] using len
  have term := terminal_value β α cs (leaf_shape hc) g τ r hτ hr (wires g r) (wires_ok g _ r hr)
  rw [terminal_fold] at term
  refine Eq.trans ?_ term
  exact congrArg Prod.fst (fold_eq r τ _ β cs _ (wires g r)
    (fun t => values_eq h t x bs len) (wires_length g r) Verifier.tables (0,0))

end MldsaGkr.Prover.Rows
