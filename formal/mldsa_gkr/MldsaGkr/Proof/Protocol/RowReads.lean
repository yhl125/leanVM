import MldsaGkr.Proof.Protocol.RowScalars
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.Records
open LeanVM.Parameters
noncomputable section
set_option maxRecDepth 4096

abbrev OwnShape (xs : List (List E)) :=
  xs.map List.length = Data.rowTemplates.map (fun t => t.columns - t.views)

def ownMsg (xs : List (List E)) (t : ConstraintTable) := xs.getD (Verifier.tables.idxOf t) []
def readColumns (xs : List (List E)) (sb : List E) (t : ConstraintTable) :=
  match t with
  | .sb => sb ++ ownMsg xs t
  | .hd => (ownMsg xs .he).take 32 ++ ownMsg xs t
  | _ => ownMsg xs t

def ownOpen (r : List E) (t : ConstraintTable) (v : E) (j : Nat) : RowOpening :=
  ⟨columnOffset t 0 ((tableData t).views+j), r.take (rho t), r.drop 14, v⟩

def sbOpen (r : List E) (v : E) (j : Nat) : RowOpening :=
  ⟨columnOffset .sj 0 j,(r.take 14).drop 8,r.drop 14,v⟩

def reportedOpen (r : List E) (xs : List (List E)) (sb : List E) : List RowOpening :=
  (Verifier.tables.zip xs).flatMap (fun (t,vs) => vs.zipIdx.map fun (v,j) => ownOpen r t v j) ++
    sb.zipIdx.map fun (v,j) => sbOpen r v j

theorem ownShape_len {xs : List (List E)} (hs : OwnShape xs) : xs.length = 9 := by
  have e := congrArg List.length hs
  simpa only [List.length_map,show Data.rowTemplates.length = 9 by decide] using e

private theorem table_idx (t : ConstraintTable) : Verifier.tables.idxOf t < 9 ∧
    Verifier.tables[Verifier.tables.idxOf t]? = some t ∧
    Data.rowTemplates[Verifier.tables.idxOf t]? = some (tableData t) := by cases t <;> exact ⟨by decide,rfl,rfl⟩

theorem own_length {xs : List (List E)} (hs : OwnShape xs) (t : ConstraintTable) :
    (ownMsg xs t).length = (tableData t).columns - (tableData t).views := by
  have idx : Verifier.tables.idxOf t < xs.length := (ownShape_len hs).symm ▸ (table_idx t).1
  have e := congrArg (fun ls : List Nat => ls[Verifier.tables.idxOf t]?) hs
  simp only [List.getElem?_map,(table_idx t).2.2,List.getElem?_eq_getElem idx,Option.map_some,
    Option.some.injEq] at e
  simpa only [ownMsg,List.getD_eq_getElem _ _ idx] using e

private theorem mem_own {xs : List (List E)} (hs : OwnShape xs) (t : ConstraintTable) :
    (t,ownMsg xs t) ∈ Verifier.tables.zip xs := by
  let k := Verifier.tables.idxOf t
  have ht : k < Verifier.tables.length := (table_idx t).1
  have hx : k < xs.length := (ownShape_len hs).symm ▸ (table_idx t).1
  have eq : Verifier.tables[k] = t := by
    have he := (table_idx t).2.1
    change Verifier.tables[k]? = some t at he
    simpa only [List.getElem?_eq_getElem ht, Option.some.injEq] using he
  have h : k < (Verifier.tables.zip xs).length := by simp [ht,hx]
  refine List.mem_iff_getElem.mpr ⟨k,h,?_⟩
  rw [List.getElem_zip,eq]
  exact congrArg (t,·) (List.getD_eq_getElem xs [] hx).symm

private theorem mem_indexed {A : Type} (xs : List A) (k : Nat) (hk : k < xs.length) :
    (xs[k],k) ∈ xs.zipIdx := by
  have hi : k < xs.zipIdx.length := by simpa using hk
  exact List.mem_iff_getElem.mpr ⟨k,hi,by simp [List.getElem_zipIdx]⟩

private theorem true_own {p} (g : Stack (2^p)) (r : List E) (xs : List (List E)) (sb : List E)
    (hs : OwnShape xs) (truth : ∀ o ∈ reportedOpen r xs sb, o.value = openingValue g o)
    (t : ConstraintTable) (j : Nat) (hj : j < (ownMsg xs t).length) :
    (ownMsg xs t).getD j 0 = openingValue g (ownOpen r t 0 j) := by
  let vs := ownMsg xs t
  have hm : ownOpen r t vs[j] j ∈ reportedOpen r xs sb :=
    List.mem_append_left _ (List.mem_flatMap.mpr ⟨(t,vs),mem_own hs t,
      List.mem_map.mpr ⟨(vs[j],j),mem_indexed vs j hj,rfl⟩⟩)
  rw [List.getD_eq_getElem _ _ hj]
  exact truth _ hm

private theorem true_sb {p} (g : Stack (2^p)) (r : List E) (xs : List (List E)) (sb : List E)
    (truth : ∀ o ∈ reportedOpen r xs sb, o.value = openingValue g o)
    (k : Nat) (hk : k < sb.length) :
    sb.getD k 0 = openingValue g (sbOpen r 0 k) := by
  rw [List.getD_eq_getElem _ _ hk]
  exact truth _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨(sb[k],k),mem_indexed sb k hk,rfl⟩))

private theorem split_cols (t : ConstraintTable) (xs : List (List E)) (sb : List E) :
    readColumns xs sb t =
      (match t with | .sb => sb | .hd => (ownMsg xs .he).take 32 | _ => []) ++ ownMsg xs t := by
  cases t <;> rfl

private def borrowed (t : ConstraintTable) (xs : List (List E)) (sb : List E) : List E :=
  match t with | .sb => sb | .hd => (ownMsg xs .he).take 32 | _ => []

set_option maxHeartbeats 700000 in
theorem reported_columns {p} (g : Stack (2^p)) (pr : Prior E p) (r : List E) (hr : r.length = dim p)
    (xs : List (List E)) (sb : List E) (hs : OwnShape xs) (hb : sb.length = 11)
    (truth : ∀ o ∈ reportedOpen r xs sb, o.value = openingValue g o) :
    columnOK pr g r (readColumns xs sb) := by
  intro t
  let data := tableData t
  let view := borrowed t xs sb
  have len : view.length = data.views := by
    cases t <;> dsimp [view,borrowed,data] <;> first | rfl | exact hb | (simp only [List.length_take,own_length hs]; decide)
  have col : readColumns xs sb t = view ++ ownMsg xs t := split_cols t xs sb
  have dims : data.views ≤ data.columns ∧ data.columns = t.primary+t.gates := by cases t <;> decide
  have vbound := dims.1
  have cdim := dims.2
  rw [col]
  refine ⟨by simp only [List.length_append,len,own_length hs]; change data.views + (data.columns-data.views) = data.columns; lia,?_⟩
  intro k hk
  by_cases hview : k < view.length
  · simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left hview]
    change view.getD k 0 = _
    cases t with
    | sb =>
      exact (true_sb g r xs sb truth k hview).trans (sb_column g pr k (hview.trans_eq hb) r hr).symm
    | hd =>
      have h32 : k < 32 := hview.trans_eq len
      have hhe : k < (ownMsg xs .he).length := by rw [own_length hs]; exact h32.trans_le (by decide)
      have val : view.getD k 0 = (ownMsg xs .he).getD k 0 := by
        rw [List.getD_eq_getElem _ _ hview,List.getD_eq_getElem _ _ hhe]
        exact List.getElem_take ..
      have ov := true_own g r xs sb hs truth .he k hhe
      simp only [ownOpen,show (tableData .he).views = 0 by decide,Nat.zero_add,show rho .he = 0 by decide,
        List.take_zero] at ov
      exact val.trans (ov.trans (hd_column g pr k h32 r hr).symm)
    | rd | zd | xa | sc | sj | he | ah => exact False.elim (Nat.not_lt_zero _ hview)
  · let j := k-data.views
    have hk' : data.views+j = k := by dsimp [j]; lia
    have hj : j < (ownMsg xs t).length := by rw [own_length hs]; change k-data.views < data.columns-data.views; lia
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (Nat.le_of_not_gt hview),len]
    change (ownMsg xs t).getD j 0 = _
    refine (true_own g r xs sb hs truth t j hj).trans ?_
    unfold ownOpen
    change openingValue g ⟨columnOffset t 0 (data.views+j),_,_,0⟩ = _
    rw [hk']
    exact (own_column g pr t k (by change data.views ≤ k; lia) hk r hr).symm

theorem read_columns_list (xs : List (List E)) (sb : List E) (hs : OwnShape xs) :
    (xs.zipIdx.map fun (v,i) => match i with
      | 5 => sb ++ v
      | 6 => ((xs.getD 7 []).take 32) ++ v
      | _ => v) = Verifier.tables.map (readColumns xs sb) := by
  have hl := ownShape_len hs
  apply List.ext_getElem
  · simp [hl]; rfl
  · intro i hi hj
    have lt : i < 9 := by simpa only [List.length_map,List.length_zipIdx,hl] using hi
    have hx : i < xs.length := hl ▸ lt
    simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rw [←List.getD_eq_getElem xs [] hx]
    interval_cases i <;> rfl

end
end MldsaGkr.Proof.Protocol

