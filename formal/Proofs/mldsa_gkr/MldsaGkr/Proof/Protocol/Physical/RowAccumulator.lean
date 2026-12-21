import MldsaGkr.Proof.Protocol.Physical.RowScalars
import MldsaGkr.Proof.Protocol.Physical.RowSeries

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable PointClaim)
open MldsaGkr.Verifier.Sets (rho tableData sources)
open MldsaGkr.Reduction
open Reduction.RowConstraints (Item)
open Row
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
noncomputable section
set_option maxRecDepth 65536
variable (v : Variant)

def rowPad (t : ConstraintTable) (r : List E) := prodE ((r.take (layout v).rowLog).drop (rho v t))
def rowWeight (t : ConstraintTable) (τ r : List E) := rowPad v t r *
  eqEval (τ.take (rho v t)) (r.take (rho v t)) * eqEval (τ.drop (layout v).rowLog) (r.drop (layout v).rowLog)
def residualList (t : ConstraintTable) (r c : List E) :=
  Verifier.Sets.constraints (tableData v t) c (publicCols v t (r.take (rho v t)))
def leafScalar (t : ConstraintTable) (r c : List E) (β : E) :=
  Verifier.Sets.rowLeaf v t c (publicCols v t (r.take (rho v t))) (posWord (r.drop (layout v).rowLog)) β

private def leafAdd (t : ConstraintTable) (r ws : List E) (cs : List PointClaim) (k : Nat) (acc : E) :=
  rowPad v t r * ws.getD ((layout v).equations+k) 0 * eqEval (cs.getD k ([],0)).1 (r.take (rho v t) ++ r.drop (layout v).rowLog) * acc

private def nextAcc (r τ ws : List E) (β : E) (cs : List PointClaim)
    (s : E × Nat) (acc : ConstraintTable × List E) : E × Nat :=
  let (t,c) := acc
  let rs := residualList v t r c
  let a := s.1 + rowWeight v t τ r * dot (ws.drop s.2) rs
  let z := (sources.idxOf? t).elim 0 (fun k => leafAdd v t r ws cs k (leafScalar v t r c β))
  (a+z,s.2+rs.length)

theorem terminal_fold (r τ ws : List E) (β : E) (cs : List PointClaim) (cols : List (List E)) :
    Verifier.Sets.terminal v r τ ws β cs cols =
      ((Verifier.tables.zip cols).foldl (nextAcc v r τ ws β cs) (0,0)).1 := by
  delta Verifier.Sets.terminal
  change (forIn (m := Id) (Verifier.tables.zip cols) ((0 : E),0) _).1 = _
  let step (acc : ConstraintTable × List E) (s : E × Nat) : Id (ForInStep (E × Nat)) :=
    pure (.yield (nextAcc v r τ ws β cs s acc))
  refine Eq.trans (b := (forIn (Verifier.tables.zip cols) ((0 : E),0) step).1) ?_ ?_
  on_goal 2 =>
    unfold step
    rw [List.forIn_pure_yield_eq_foldl]
    rfl
  unfold step
  apply congrArg (fun f : ConstraintTable × List E → E × Nat → Id (ForInStep (E × Nat)) =>
    (forIn (m := Id) (Verifier.tables.zip cols) ((0 : E),0) f).1)
  funext ⟨t,c⟩ s
  change (match sources.idxOf? t with | some k => _ | _ => _) = _
  cases h : sources.idxOf? t with
  | none =>
    simp only [nextAcc,h,Option.elim_none,add_zero]
    rfl
  | some k =>
    cases h₂ : cs.getD k ([],0) with
    | mk pt y =>
      simp only [nextAcc,h,Option.elim_some,leafAdd,h₂]
      rfl

def residualItems (ts : List ConstraintTable) := ts.flatMap (fun t => (entries v t).map (Item.row t))
private theorem item_len : (residualItems v Verifier.tables).length = (layout v).equations := by
  change (Verifier.tables.flatMap fun t => (entries v t).map (Item.row t)).length = _
  simp only [List.length_flatMap,List.length_map]
  cases v <;> rfl

/-- Reordering only the six independent leaf summands interleaves each one with its source table. -/
private theorem leaf_order (α : E) (f : ConstraintTable → E) :
    (Verifier.tables.map fun t => (sources.idxOf? t).elim 0 (fun k => α^((layout v).equations+k)*f t)).sum =
      rowSeries α f (layout v).equations sources := by
  change (_ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + 0))))))))) = _
  change α^((layout v).equations+5)*f .rd+(0+(α^(layout v).equations*f .xa+(α^((layout v).equations+1)*f .sc+(α^((layout v).equations+4)*f .sj+
    (0+(α^((layout v).equations+2)*f .hd+(0+(α^((layout v).equations+3)*f .ah+0)))))))) =
      α^(layout v).equations*f .xa+(α^((layout v).equations+1)*f .sc+(α^((layout v).equations+2)*f .hd+(α^((layout v).equations+3)*f .ah+(α^((layout v).equations+4)*f .sj+(α^((layout v).equations+5)*f .rd+0)))))
  abel

private theorem prior_leaf_at {p} (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos v).map (·+p))
    {t : ConstraintTable} {k : Nat} (hs : sources.idxOf? t = some k) :
    leafPoint v (rowPrior v (p := p) β cs) t = (cs.getD k ([],0)).1 := by
  have len : cs.length = 6 := by simpa only [List.length_map,show (Verifier.Sets.Data.productRhos v).length = 6 by cases v <;> rfl] using congrArg List.length shape
  have data : ∃ t' : ProductDescent.Tree, ProductDescent.tables[k]? = some t' ∧
      ProductDescent.rowTable t' = t ∧ k < 6 := by
    cases t <;> delta sources at hs <;> first | contradiction | (cases hs; exact ⟨_,rfl,rfl,by decide⟩)
  obtain ⟨t',hv,ht,hk⟩ := data
  have ht' : k < ProductDescent.tables.length := hk
  have hc : k < cs.length := len ▸ hk
  have hm : (t',cs.getD k ([],0)) ∈ ProductDescent.tables.zip cs := by
    refine List.mem_iff_getElem.mpr ⟨k,by simp [ht',hc],?_⟩
    rw [List.getElem_zip,List.getD_eq_getElem _ _ hc]
    exact congrArg (·,cs[k]) (by simpa only [List.getElem?_eq_getElem ht',Option.some.injEq] using hv)
  rw [←ht]
  exact congrArg Prod.fst (product_row_prior v β cs shape hm)

private def summand {p} (pr : Prior v E p) (g : MldsaGkr.Bridge.Sets.Stack (2^p)) (τ r : List E) (z : Item) :=
  selector v z.table (pointFor v pr (fun i => τ.getD i.val 0) z) (fun i => r.getD i.val 0) *
    body v (basisImage v pr) (rowEval v pr g r) z

private theorem option_value (o : Option Nat) (f g : Nat → E)
    (h : ∀ k, o = some k → f k = g k) : o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some k => exact h k rfl

private theorem source_bounds (t : ConstraintTable) (k : Nat) (hs : sources.idxOf? t = some k) :
    k < 6 ∧ t ∈ sources := by
  cases t <;> delta sources at hs <;> first | contradiction | (cases hs; decide)

set_option maxHeartbeats 450000 in
private theorem update_row {p} (β α : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos v).map (·+p))
    (g : MldsaGkr.Bridge.Sets.Stack (2^p)) (τ r : List E) (hτ : τ.length = dim v p) (hr : r.length = dim v p)
    (cols : ConstraintTable → List E) (ok : columnOK v (rowPrior v β cs) g r cols)
    (t : ConstraintTable) (acc : E) (off : Nat) (en : off+(entries v t).length ≤ ((layout v).equations+6)) :
    let f := summand v (rowPrior v β cs) g τ r
    nextAcc v r τ (powers α ((layout v).equations+6)) β cs (acc,off) (t,cols t) =
      (acc + rowSeries α f off ((entries v t).map (Item.row t)) +
        (sources.idxOf? t).elim 0 (fun k => α^((layout v).equations+k)*f (.leaf t)), off+(entries v t).length) := by
  let pr := rowPrior v (p := p) β cs
  let f := summand v pr g τ r
  let b := fun w => body v (basisImage v pr) (rowEval v pr g r) (.row t w)
  have vals : residualList v t r (cols t) = (entries v t).map b := executable_rows v β cs g r hr cols ok t
  have each : (fun w => f (.row t w)) = fun w => rowWeight v t τ r * b w := by
    funext w
    exact congrArg (· * b w) (selector_rows v t τ r hτ hr)
  change (_,_ ) = (acc + rowSeries α f off ((entries v t).map (Item.row t)) + _,_)
  dsimp only
  rw [vals,List.length_map,powers_dot α b off (entries v t) en,series_map,each,series_mul]
  apply congrArg (fun z => (acc + rowWeight v t τ r * rowSeries α b off (entries v t) + z,off+(entries v t).length))
  apply option_value
  intro k h
  obtain ⟨hk,ht⟩ := source_bounds t k h
  rw [leafAdd,powers_getD α (by lia),show leafScalar v t r (cols t) β =
    body v (basisImage v pr) (rowEval v pr g r) (.leaf t) from executable_leaf v β cs g r hr cols ok t ht]
  change _ = α^((layout v).equations+k) * (selector v t (priorPoint v pr t) (fun i => r.getD i.val 0) * _)
  rw [selector_leaf v t pr r hr,prior_leaf_at v β cs shape h]
  unfold rowPad
  ring

private theorem fold_rows (α : E) (f : Item → E) (cols : ConstraintTable → List E)
    (step : E × Nat → ConstraintTable × List E → E × Nat)
    (one : ∀ t acc off, off+(entries v t).length ≤ ((layout v).equations+6) → step (acc,off) (t,cols t) =
      (acc+rowSeries α f off ((entries v t).map (Item.row t))+
        (sources.idxOf? t).elim 0 (fun k => α^((layout v).equations+k)*f (.leaf t)),off+(entries v t).length))
    (ts : List ConstraintTable) (acc : E) (off : Nat) (lim : off+(residualItems v ts).length ≤ ((layout v).equations+6)) :
    ((ts.zip (ts.map cols)).foldl step (acc,off)).1 =
      acc + rowSeries α f off (residualItems v ts) +
        (ts.map fun t => (sources.idxOf? t).elim 0 (fun k => α^((layout v).equations+k)*f (.leaf t))).sum := by
  induction ts generalizing acc off with
  | nil => simp [residualItems,rowSeries]
  | cons t ts ih =>
    have rs : residualItems v (t::ts) = (entries v t).map (Item.row t) ++ residualItems v ts := rfl
    rw [rs,List.length_append,List.length_map] at lim
    rw [rs,series_append,List.length_map,List.map_cons,List.zip_cons_cons,List.foldl_cons,one _ _ _ (by lia),
      ih _ _ (by lia),List.map_cons,List.sum_cons]
    abel

/-- On the actual column messages, the final scalar of row constraints is the evaluation reduced by its quartics. -/
theorem terminal_value {p} (β α : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos v).map (·+p))
    (g : MldsaGkr.Bridge.Sets.Stack (2^p)) (τ r : List E) (hτ : τ.length = dim v p) (hr : r.length = dim v p)
    (cols : ConstraintTable → List E) (ok : columnOK v (rowPrior v β cs) g r cols) :
    Verifier.Sets.terminal v r τ (powers α ((layout v).equations+6)) β cs (Verifier.tables.map cols) =
      MvPolynomial.eval (fun i => r.getD i.val 0) (row_table_poly v (rowPrior v β cs) g (fun i => τ.getD i.val 0) α) := by
  let pr := rowPrior v (p := p) β cs
  let f := summand v pr g τ r
  rw [terminal_fold,eval_row,terminal_series]
  change _ = rowSeries α f 0 (residualItems v Verifier.tables ++ sources.map Item.leaf)
  rw [series_append,series_map,item_len,Nat.zero_add,←leaf_order]
  rw [fold_rows v α f cols _ (update_row v β α cs shape g τ r hτ hr cols ok) Verifier.tables 0 0
      (by rw [item_len]; omega),zero_add]

end
end MldsaGkr.Proof.Protocol.Physical
