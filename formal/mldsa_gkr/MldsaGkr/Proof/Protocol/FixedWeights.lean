import MldsaGkr.Proof.Protocol.Scatter
import MldsaGkr.Reduction.GadgetLayer

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def wireGate {n} (g : Gate n) := (g.z.map Fin.val,g.x.map Fin.val,g.y.map Fin.val)

private def embedPos {live : Nat} (i : Fin live) : FixedProjection.Position live :=
  i.castLE (Nat.le_pow_clog (b := 2) (by decide) live)

private def eqPos {live : Nat} (u : Local live → E) (i : Fin live) :=
  weight u ((address _).symm (embedPos i))

private theorem padded_sum {live : Nat} (u : Local live → E) (f : FixedProjection.Position live → E)
    (z : ∀ j, live ≤ j.val → f j = 0) :
    (∑ b, weight u b * f (address _ b)) = ∑ i : Fin live, eqPos u i * f (embedPos i) := by
  let h := Nat.le_pow_clog (b := 2) (by decide) live
  let e := fun i : Fin live => (address (Nat.clog 2 live)).symm (i.castLE h)
  symm
  apply Fintype.sum_of_injective e ((address _).symm.injective.comp (Fin.castLE_injective h))
  · intro j hj
    have out : live ≤ (address _ j).val := by
      by_contra! hin
      exact hj ⟨⟨_,hin⟩,(address _).symm_apply_apply j⟩
    rw [z _ out,mul_zero]
  · intro j
    simp only [e,eqPos,embedPos,Equiv.apply_symm_apply]

private theorem transpose_live {live n : Nat} (L : Fin live → Gate n) (u : Local live → E)
    (d : Fin 3) (i : Fin n) :
    transpose L u d i = ∑ j : Fin live, eqPos u j * incidence (tapList (L j) d) i := by
  rw [GadgetLayer.transpose,padded_sum u (fun j => incidence (tapList (gateAt L j) d) i)]
  · apply sum_congr rfl
    intro j _
    have hg : gateAt L (embedPos j) = L j := dite_eq_left j.isLt
    rw [hg]
  · intro j hj
    simp only [gateAt,Nat.not_lt.mpr hj,dite_false]
    fin_cases d <;> simp [tapList,incidence]

private theorem zipPrefix {α β : Type} {m n : Nat} (h : m ≤ n) (a : Fin m → α) (b : Fin n → β) :
    (List.ofFn a).zip (List.ofFn b) = List.ofFn (fun j => (a j,b (j.castLE h))) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp only [List.getElem_zip,List.getElem_ofFn]
    rfl

private theorem fold_dot (xs ys : List E) :
    dot xs ys = ((xs.zip ys).map (fun q => q.1*q.2)).sum := by
  rw [dot,List.foldl_add_eq_add_sum,zero_add]
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih => cases ys <;> simp [List.zipWith,ih]

theorem fixed_local_weight {live : Nat} (a : Fin live → E) (u : Local live → E) :
    dot (eqKernel (List.ofFn u)) (List.ofFn a) = localWeight a u := by
  rw [localWeight,padded_sum u _ (fun j h => by simp [weightAt,Nat.not_lt.mpr h])]
  have swap (xs ys : List E) : dot xs ys = dot ys xs := by
    simp only [dot,List.foldl_add_eq_add_sum,zero_add]
    induction xs generalizing ys with
    | nil => simp
    | cons x xs ih => cases ys <;> simp [ih,mul_comm]
  rw [swap,kernel_ofFn,fold_dot,zipPrefix (Nat.le_pow_clog (b := 2) (by decide) live),
    List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro j _
  simp [eqPos,embedPos,weightAt,mul_comm]

private def scatterGate {n} (a : Array E) (g : Gate n) (w β : E) : Array E :=
  let add (v : Array E) (ts : List (Fin n)) (scale : E) :=
    (ts.map Fin.val).foldl (fun a j => a.modify j (·+scale)) v
  add (add (add a g.z w) g.x (w*β)) g.y (w*β*β)

private theorem scatterSize (a : Array E) (ts : List Nat) (s : E) :
    (ts.foldl (fun v j => v.modify j (·+s)) a).size = a.size := by
  exact scatter_size id (fun _ => s) ts a

private theorem sizeGate {n} (a : Array E) (g : Gate n) (w β : E) :
    (scatterGate a g w β).size = a.size := by simp only [scatterGate,scatterSize]

private theorem scatterCount {n} (a : Array E) (ts : List (Fin n)) (s : E) (i : Fin n)
    (h : i.val < a.size) :
    ((ts.map Fin.val).foldl (fun a j => a.modify j (·+s)) a).getD i 0 =
      a.getD i 0 + s * incidence ts i := by
  have base := scatter_sum (fun j : Nat => j) (fun _ => s) (ts.map Fin.val) a i h
  rw [base,List.map_map]
  clear base
  apply congrArg (a.getD i 0 + ·)
  induction ts with
  | nil => simp [incidence]
  | cons j ts ih =>
    simp only [List.map_cons,List.sum_cons,ih,incidence,List.count_cons,Nat.cast_add,mul_add]
    by_cases he : j = i <;> simp_all [Fin.ext_iff,Function.comp_def,add_comm]

private def contribution {n} (g : Gate n) (w β : E) (i : Fin n) :=
  w * incidence g.z i + w*β * incidence g.x i + w*β*β * incidence g.y i

private theorem gateGet {n} (a : Array E) (g : Gate n) (w β : E) (i : Fin n) (h : i.val < a.size) :
    (scatterGate a g w β).getD i 0 = a.getD i 0 + contribution g w β i := by
  unfold scatterGate
  rw [scatterCount _ _ _ _ (by simpa only [scatterSize] using h),
    scatterCount _ _ _ _ (by simpa only [scatterSize] using h), scatterCount _ _ _ _ h]
  simp only [contribution,add_assoc]

private def gateFold {n} (a : Array E) (ts : List (Gate n × E)) (β : E) :=
  ts.foldl (fun v (g,w) => scatterGate v g w β) a

private theorem foldSize {n} (a : Array E) (ts : List (Gate n × E)) (β : E) :
    (gateFold a ts β).size = a.size := by
  induction ts generalizing a with
  | nil => rfl
  | cons t ts ih => exact (ih _).trans (sizeGate ..)

private theorem foldGet {n} (a : Array E) (ts : List (Gate n × E)) (β : E) (i : Fin n) (h : i.val < a.size) :
    (gateFold a ts β).getD i 0 = a.getD i 0 + (ts.map (fun t => contribution t.1 t.2 β i)).sum := by
  induction ts generalizing a with
  | nil => simp [gateFold]
  | cons t ts ih =>
    change (gateFold (scatterGate a t.1 t.2 β) ts β).getD i 0 = _
    rw [ih _ (by simpa only [sizeGate] using h),gateGet _ _ _ _ _ h]
    simp [add_assoc]

private theorem folded_weights {live n} (L : Fin live → Gate n) (u : Local live → E) (β : E) :
    (gateFold (Array.replicate n 0) ((List.ofFn L).zip (eqKernel (List.ofFn u))) β).toList =
      List.ofFn (newWeights L u β) := by
  let arr := gateFold (Array.replicate n 0) ((List.ofFn L).zip (eqKernel (List.ofFn u))) β
  have sz : arr.size = n := by simp only [arr,foldSize,Array.size_replicate]
  apply extArray arr _ sz
  intro k
  have hk : k.val < (Array.replicate n (0:E)).size := by simp
  unfold arr
  rw [foldGet _ _ _ _ hk]
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hk,Array.getElem_replicate,
    Option.getD_some,zero_add]
  rw [kernel_ofFn,zipPrefix (Nat.le_pow_clog (b := 2) (by decide) live),List.map_ofFn,List.sum_ofFn]
  simp only [newWeights,batch,Sumcheck.powers_eval,Fin.sum_univ_succ,transpose_live,
    tapList,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,Function.comp_apply,contribution,eqPos,embedPos]
  simp only [sum_mul, ←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

local macro "programScatter" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Gadget `MldsaGkr.Verifier.scatter))

/-- Each native scatter has the coefficient of the transpose reduction's stage transpose, including repeated taps. -/
theorem fixed_weights {live n} (L : Fin live → Gate n) (u : Local live → E) (β : E) :
    ((((List.ofFn L).map wireGate).zip (eqKernel (List.ofFn u))).foldl (fun a (g,w) =>
      programScatter (programScatter (programScatter a g.1 w) g.2.1 (w*β)) g.2.2 (w*β*β))
      (Array.replicate n 0)).toList = List.ofFn (newWeights L u β) := by
  rw [←folded_weights,List.zip_map_left,List.foldl_map]
  rfl

end
end MldsaGkr.Proof.Protocol
