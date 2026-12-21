import MldsaGkr.Proof.Protocol.Physical.RowPolynomial
import MldsaGkr.Proof.Protocol.RowTarget

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable PointClaim pinE_embed)
open Verifier.Sets (rho sources)
open Reduction.RowConstraints (Item)
open Row
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
variable (v : Variant)
set_option maxRecDepth 65536

def rowPrior {p : Nat} (β : E) (leaves : List PointClaim) : Prior v E p where
  embed := pinE_embed
  beta := β
  leafRow t i := (leaves.getD (sources.idxOf t) ([],0)).1.getD i.val 0
  leafPos t i := (leaves.getD (sources.idxOf t) ([],0)).1.getD (rho v t+i.val) 0
  claimed t := (leaves.getD (sources.idxOf t) ([],0)).2

private def sourceTable : Item → Option ConstraintTable
  | .row .. => none
  | .leaf t => some t

private theorem tagged_target {p : Nat} (pr : Prior v E p) (q : Item) :
    targetFor v pr q = (sourceTable q).elim 0 pr.claimed := by cases q <;> rfl

private def rowItems := Verifier.tables.flatMap (fun t => (entries v t).map (Item.row t))

private theorem rowItems_len : (rowItems v).length = (layout v).equations := by
  unfold rowItems
  simp only [List.length_flatMap,List.length_map]
  cases v <;> rfl

private theorem source_row (i : Nat) (h : i < (rowItems v).length) :
    sourceTable (rowItems v)[i] = none := by
  have hm := List.getElem_mem (l := rowItems v) h
  obtain ⟨t,_,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨w,_,he⟩ := List.mem_map.mp hm
  rw [←he]
  rfl

set_option maxHeartbeats 1500000

/-- The row residuals have zero target. Each of the following powers multiplies the
    value sent by PRODUCT for that source, in wire order. -/
theorem row_target {p : Nat} (β α : E) (cs : List PointClaim) (hcs : cs.length = 6) :
    target v (rowPrior v (p := p) β cs) α = dot ((powers α ((layout v).equations+6)).drop (layout v).equations) (cs.map Prod.snd) := by
  let pr := rowPrior v (p := p) β cs
  let f := fun j : Nat => α^j * (sourceTable ((items v).getD j (.leaf .ah))).elim 0 pr.claimed
  have term (j : Fin (batchDegree v+1)) :
      α^j.val * targetFor v pr (item v j) = f j.val := by
    have hj : j.val < (items v).length := by simpa only [item_count] using j.isLt
    rw [tagged_target]
    simp only [f,List.getD_eq_getElem _ _ hj,item]
  rw [target, Finset.sum_congr rfl (fun j _ => term j), Fin.sum_univ_eq_sum_range,
    show batchDegree v+1 = (layout v).equations+6 by unfold batchDegree; omega, Finset.sum_range_add]
  have zero (j : Nat) (hj : j < (layout v).equations) : f j = 0 := by
    have e : j < (rowItems v).length := by rwa [rowItems_len]
    unfold f
    change _ * (sourceTable ((rowItems v ++ _).getD j _)).elim 0 _ = _
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left e,
      List.getElem?_eq_getElem e, Option.getD_some, source_row, Option.elim_none, mul_zero]
  rw [sum_eq_zero (fun j hj => zero j (mem_range.mp hj)), zero_add]
  have plen : ((powers α ((layout v).equations+6)).drop (layout v).equations).length = 6 := by
    simp only [List.length_drop, Whir.Sound.length_powers, Nat.add_sub_cancel_left]
  rw [dot_eq _ _ (by simp only [plen, List.length_map,hcs]), plen]
  apply sum_congr rfl
  intro i hi
  have hb : i < 6 := mem_range.mp hi
  have hsrc : i < sources.length := hb
  have hci : i < cs.length := hcs ▸ hb
  have idx : sources.idxOf sources[i] = i := by
    have cert : ∀ j : Fin 6, sources.idxOf (sources[j.val]'j.isLt) = j.val := by decide
    exact cert ⟨i,hb⟩
  have hpow : ((powers α ((layout v).equations+6)).drop (layout v).equations).getD i 0 = α^((layout v).equations+i) := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]
    exact powers_getD α (by lia)
  rw [hpow]
  apply congrArg (α^((layout v).equations+i) * ·)
  change (sourceTable ((rowItems v ++ sources.map Item.leaf).getD ((layout v).equations+i) _)).elim 0 _ = _
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_append_right (show (rowItems v).length ≤ (layout v).equations+i by rw [rowItems_len]; lia),
    rowItems_len, Nat.add_sub_cancel_left,List.getElem?_map,List.getElem?_eq_getElem hsrc,
    Option.map_some, Option.getD_some, sourceTable,Option.elim_some,pr,rowPrior,idx,
    List.getElem?_eq_getElem hci]

end
end MldsaGkr.Proof.Protocol.Physical
