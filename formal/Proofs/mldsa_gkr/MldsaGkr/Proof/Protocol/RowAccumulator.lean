import MldsaGkr.Proof.Protocol.RowScalars
import MldsaGkr.Proof.Protocol.RowSeries
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
noncomputable section
set_option maxRecDepth 10000
local macro "nativeTerminal" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.terminal))

def rowPad (t : ConstraintTable) (r : List E) := prodE ((r.take 14).drop (rho t))
def rowWeight (t : ConstraintTable) (τ r : List E) := rowPad t r *
  eqEval (τ.take (rho t)) (r.take (rho t)) * eqEval (τ.drop 14) (r.drop 14)
def residualList (t : ConstraintTable) (r c : List E) :=
  programConstraints (tableData t) c (publicCols t (r.take (rho t)))
def leafScalar (t : ConstraintTable) (r c : List E) (β : E) :=
  programLeaf t c (publicCols t (r.take (rho t))) (posWord (r.drop 14)) β

private def leafAdd (t : ConstraintTable) (r ws : List E) (cs : List PointClaim) (k : Nat) (v : E) :=
  rowPad t r * ws.getD (451+k) 0 * eqEval (cs.getD k ([],0)).1 (r.take (rho t) ++ r.drop 14) * v

private def nextAcc (r τ ws : List E) (β : E) (cs : List PointClaim)
    (s : E × Nat) (v : ConstraintTable × List E) : E × Nat :=
  let (t,c) := v
  let rs := residualList t r c
  let a := s.1 + rowWeight t τ r * dot (ws.drop s.2) rs
  let z := (sources.idxOf? t).elim 0 (fun k => leafAdd t r ws cs k (leafScalar t r c β))
  (a+z,s.2+rs.length)

local macro "unfoldTerminal" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.terminal)
  `(tactic| unfold $id:ident)

theorem terminal_fold (r τ ws : List E) (β : E) (cs : List PointClaim) (cols : List (List E)) :
    nativeTerminal r τ ws β cs cols =
      ((Verifier.tables.zip cols).foldl (nextAcc r τ ws β cs) (0,0)).1 := by
  unfoldTerminal
  change (forIn (m := Id) (Verifier.tables.zip cols) ((0 : E),0) _).1 = _
  let step (v : ConstraintTable × List E) (s : E × Nat) : Id (ForInStep (E × Nat)) :=
    pure (.yield (nextAcc r τ ws β cs s v))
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

def residualItems (ts : List ConstraintTable) := ts.flatMap (fun t => (entries t).map (Item.row t))
private theorem item_len : (residualItems Verifier.tables).length = 451 := by
  change (RowConstraints.tables.flatMap fun t => (entries t).map (Item.row t)).length = _
  simp only [List.length_flatMap,List.length_map,census]
  rfl

/-- Reordering only the six independent leaf summands interleaves each one with its source table. -/
private theorem leaf_order (α : E) (f : ConstraintTable → E) :
    (Verifier.tables.map fun t => (sources.idxOf? t).elim 0 (fun k => α^(451+k)*f t)).sum =
      rowSeries α f 451 sources := by
  change (_ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + (_ + 0))))))))) = _
  change α^456*f .rd+(0+(α^451*f .xa+(α^452*f .sc+(α^455*f .sj+
    (0+(α^453*f .hd+(0+(α^454*f .ah+0)))))))) =
      α^451*f .xa+(α^452*f .sc+(α^453*f .hd+(α^454*f .ah+(α^455*f .sj+(α^456*f .rd+0)))))
  abel

private theorem prior_leaf_at {p} (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p))
    {t : ConstraintTable} {k : Nat} (hs : sources.idxOf? t = some k) :
    ProductDescent.leafPoint (Protocol.rowPrior (p := p) β cs) t = (cs.getD k ([],0)).1 := by
  have len : cs.length = 6 := by simpa only [List.length_map,show Data.productRhos.length = 6 by decide] using congrArg List.length shape
  have data : ∃ t' : ProductDescent.Tree, ProductDescent.tables[k]? = some t' ∧
      ProductDescent.rowTable t' = t ∧ k < 6 := by
    cases t <;> simp only [sources] at hs <;> first | contradiction | (cases hs; exact ⟨_,rfl,rfl,by decide⟩)
  obtain ⟨t',hv,ht,hk⟩ := data
  have ht' : k < ProductDescent.tables.length := hk
  have hc : k < cs.length := len ▸ hk
  have hm : (t',cs.getD k ([],0)) ∈ ProductDescent.tables.zip cs := by
    refine List.mem_iff_getElem.mpr ⟨k,by simp [ht',hc],?_⟩
    rw [List.getElem_zip,List.getD_eq_getElem _ _ hc]
    exact congrArg (·,cs[k]) (by simpa only [List.getElem?_eq_getElem ht',Option.some.injEq] using hv)
  rw [←ht]
  exact congrArg Prod.fst (product_row_prior β cs shape hm)

private def summand {p} (pr : Prior E p) (g : MldsaGkr.Bridge.Records.Stack (2^p)) (τ r : List E) (z : Item) :=
  selector z.table (pointFor pr (fun i => τ.getD i.val 0) z) (fun i => r.getD i.val 0) *
    body (basisImage pr) (rowEval pr g r) z

private theorem option_value (o : Option Nat) (f g : Nat → E)
    (h : ∀ k, o = some k → f k = g k) : o.elim 0 f = o.elim 0 g := by
  cases o with
  | none => rfl
  | some k => exact h k rfl

private theorem source_bounds (t : ConstraintTable) (k : Nat) (hs : sources.idxOf? t = some k) :
    k < 6 ∧ t ∈ sources := by
  cases t <;> simp only [sources] at hs <;> first | contradiction | (cases hs; decide)

set_option maxHeartbeats 450000 in
private theorem update_row {p} (β α : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p))
    (g : MldsaGkr.Bridge.Records.Stack (2^p)) (τ r : List E) (hτ : τ.length = dim p) (hr : r.length = dim p)
    (cols : ConstraintTable → List E) (ok : columnOK (Protocol.rowPrior β cs) g r cols)
    (t : ConstraintTable) (v : E) (off : Nat) (en : off+(entries t).length ≤ 457) :
    let f := summand (Protocol.rowPrior β cs) g τ r
    nextAcc r τ (powers α 457) β cs (v,off) (t,cols t) =
      (v + rowSeries α f off ((entries t).map (Item.row t)) +
        (sources.idxOf? t).elim 0 (fun k => α^(451+k)*f (.leaf t)), off+(entries t).length) := by
  let pr := Protocol.rowPrior (p := p) β cs
  let f := summand pr g τ r
  let b := fun w => body (basisImage pr) (rowEval pr g r) (.row t w)
  have vals : residualList t r (cols t) = (entries t).map b := executable_rows β cs g r hr cols ok t
  have each : (fun w => f (.row t w)) = fun w => rowWeight t τ r * b w := by
    funext w
    exact congrArg (· * b w) (selector_rows t τ r hτ hr)
  change (_,_ ) = (v + rowSeries α f off ((entries t).map (Item.row t)) + _,_)
  dsimp only
  rw [vals,List.length_map,powers_dot α b off (entries t) en,series_map,each,series_mul]
  apply congrArg (fun z => (v + rowWeight t τ r * rowSeries α b off (entries t) + z,off+(entries t).length))
  apply option_value
  intro k h
  obtain ⟨hk,ht⟩ := source_bounds t k h
  rw [leafAdd,powers_getD α (by lia),show leafScalar t r (cols t) β =
    body (basisImage pr) (rowEval pr g r) (.leaf t) from executable_leaf β cs g r hr cols ok t ht]
  change _ = α^(451+k) * (selector t (priorPoint pr t) (fun i => r.getD i.val 0) * _)
  rw [selector_leaf t pr r hr,prior_leaf_at β cs shape h]
  unfold rowPad
  ring

private theorem fold_rows (α : E) (f : Item → E) (cols : ConstraintTable → List E)
    (step : E × Nat → ConstraintTable × List E → E × Nat)
    (one : ∀ t v off, off+(entries t).length ≤ 457 → step (v,off) (t,cols t) =
      (v+rowSeries α f off ((entries t).map (Item.row t))+
        (sources.idxOf? t).elim 0 (fun k => α^(451+k)*f (.leaf t)),off+(entries t).length))
    (ts : List ConstraintTable) (v : E) (off : Nat) (lim : off+(residualItems ts).length ≤ 457) :
    ((ts.zip (ts.map cols)).foldl step (v,off)).1 =
      v + rowSeries α f off (residualItems ts) +
        (ts.map fun t => (sources.idxOf? t).elim 0 (fun k => α^(451+k)*f (.leaf t))).sum := by
  induction ts generalizing v off with
  | nil => simp [residualItems,rowSeries]
  | cons t ts ih =>
    have rs : residualItems (t::ts) = (entries t).map (Item.row t) ++ residualItems ts := rfl
    rw [rs,List.length_append,List.length_map] at lim
    rw [rs,series_append,List.length_map,List.map_cons,List.zip_cons_cons,List.foldl_cons,one _ _ _ (by lia),
      ih _ _ (by lia),List.map_cons,List.sum_cons]
    abel

/-- On the actual column messages, the final scalar of row constraints is the evaluation reduced by its quartics. -/
theorem terminal_value {p} (β α : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p))
    (g : MldsaGkr.Bridge.Records.Stack (2^p)) (τ r : List E) (hτ : τ.length = dim p) (hr : r.length = dim p)
    (cols : ConstraintTable → List E) (ok : columnOK (Protocol.rowPrior β cs) g r cols) :
    nativeTerminal r τ (powers α 457) β cs (Verifier.tables.map cols) =
      MvPolynomial.eval (fun i => r.getD i.val 0) (row_table_poly (Protocol.rowPrior β cs) g (fun i => τ.getD i.val 0) α) := by
  let pr := Protocol.rowPrior (p := p) β cs
  let f := summand pr g τ r
  rw [terminal_fold,eval_row,terminal_series]
  change _ = rowSeries α f 0 (residualItems Verifier.tables ++ sources.map Item.leaf)
  rw [series_append,series_map,item_len,Nat.zero_add,←leaf_order]
  rw [fold_rows α f cols _ (update_row β α cs shape g τ r hτ hr cols ok) Verifier.tables 0 0
      (by rw [item_len]; decide),zero_add]

end
end MldsaGkr.Proof.Protocol

