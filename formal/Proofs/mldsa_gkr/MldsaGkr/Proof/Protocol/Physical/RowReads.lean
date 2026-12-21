import MldsaGkr.Proof.Protocol.Physical.RowScalars

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable RowOpening tables)
open Verifier.Sets (tableData columnOffset retained openingLayout tableId rho)
open Bridge.Sets (Stack)
open Row (Prior dim)
open LeanVM.Parameters
noncomputable section
set_option maxRecDepth 65536
variable (v : Variant)

abbrev OwnShape (xs : List (List E)) :=
  xs.map List.length = (Verifier.Sets.Data.rowTemplates v).map (fun t => t.columns - t.views)

def ownMsg (xs : List (List E)) (t : ConstraintTable) := xs.getD (Verifier.tables.idxOf t) []
def readColumns (xs : List (List E)) (sb : List E) (t : ConstraintTable) :=
  match t with
  | .sb => sb ++ ownMsg xs t
  | .hd => (ownMsg xs .he).take (tableData v .hd).views ++ ownMsg xs t
  | _ => ownMsg xs t


def reportedOpen (r : List E) (cols : List (List E)) : List RowOpening :=
  (openingLayout v).map fun o =>
    ⟨o.start, (r.drop o.axis).take o.width, r.drop (layout v).rowLog,
      (cols.getD o.table []).getD o.column 0⟩

theorem ownShape_len {xs : List (List E)} (hs : OwnShape v xs) : xs.length = 9 := by
  have e := congrArg List.length hs
  simpa only [List.length_map,show (Verifier.Sets.Data.rowTemplates v).length = 9 by cases v <;> rfl] using e

private theorem table_idx (t : ConstraintTable) : Verifier.tables.idxOf t < 9 ∧
    Verifier.tables[Verifier.tables.idxOf t]? = some t ∧
    (Verifier.Sets.Data.rowTemplates v)[Verifier.tables.idxOf t]? = some (tableData v t) := by cases v <;> cases t <;> exact ⟨by decide,rfl,rfl⟩

theorem own_length {xs : List (List E)} (hs : OwnShape v xs) (t : ConstraintTable) :
    (ownMsg xs t).length = (tableData v t).columns - (tableData v t).views := by
  have idx : Verifier.tables.idxOf t < xs.length := (ownShape_len v hs).symm ▸ (table_idx v t).1
  have e := congrArg (fun ls : List Nat => ls[Verifier.tables.idxOf t]?) hs
  simp only [List.getElem?_map,(table_idx v t).2.2,List.getElem?_eq_getElem idx,Option.map_some,
    Option.some.injEq] at e
  simpa only [ownMsg,List.getD_eq_getElem _ _ idx] using e

private theorem split_cols (t : ConstraintTable) (xs : List (List E)) (sb : List E) :
    readColumns v xs sb t =
      (match t with | .sb => sb | .hd => (ownMsg xs .he).take (tableData v .hd).views | _ => []) ++ ownMsg xs t := by
  cases t <;> rfl

private def borrowed (t : ConstraintTable) (xs : List (List E)) (sb : List E) : List E :=
  match t with | .sb => sb | .hd => (ownMsg xs .he).take (tableData v .hd).views | _ => []

theorem read_columns_list (xs : List (List E)) (sb : List E) (hs : OwnShape v xs) :
    (xs.zipIdx.map fun (x,i) => match i with
      | 5 => sb ++ x
      | 6 => ((xs.getD 7 []).take (tableData v .hd).views) ++ x
      | _ => x) = Verifier.tables.map (readColumns v xs sb) := by
  have hl := ownShape_len v hs
  apply List.ext_getElem
  · simp [hl]; rfl
  · intro i hi hj
    have lt : i < 9 := by simpa only [List.length_map,List.length_zipIdx,hl] using hi
    have hx : i < xs.length := hl ▸ lt
    simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rw [←List.getD_eq_getElem xs [] hx]
    interval_cases i <;> rfl

private theorem lookup (c : ConstraintTable → List E) (t : ConstraintTable) :
    (tables.map c).getD (tableId t) [] = c t := by cases t <;> rfl

private theorem borrowed_size (t : ConstraintTable) (xs : List (List E)) (sb : List E)
    (hs : OwnShape v xs) (hb : sb.length = 11) :
    (borrowed v t xs sb).length = (tableData v t).views := by
  cases t <;> cases v <;> dsimp only [borrowed] <;>
    first | rfl | exact hb | (rw [List.length_take,own_length _ hs]; decide +kernel)

theorem reported_columns {p} (g : Stack (2^p)) (pr : Prior v E p) (r : List E) (hr : r.length = dim v p)
    (xs : List (List E)) (sb : List E) (hs : OwnShape v xs) (hb : sb.length = 11)
    (truth : ∀ o ∈ reportedOpen v r (tables.map (readColumns v xs sb)), o.value = openingValue g o) :
    columnOK v pr g r (readColumns v xs sb) := by
  let c := readColumns v xs sb
  have size (t : ConstraintTable) : (c t).length = (tableData v t).columns := by
    have hv : (tableData v t).views ≤ (tableData v t).columns := by cases v <;> cases t <;> decide +kernel
    have eq : c t = borrowed v t xs sb ++ ownMsg xs t := split_cols v t xs sb
    rw [eq,List.length_append,borrowed_size v t xs sb hs hb,own_length v hs,Nat.add_sub_of_le hv]
  have own (t : ConstraintTable) (k : Nat) (hk : k < (tableData v t).columns)
      (lo : (tableData v t).views ≤ k) :
      (c t).getD k 0 = rowEval v pr g r t (.wire (.inl k)) := by
    let a := tableData v t
    let j := k-a.views
    have mem : (⟨tableId t,j+a.views,retained v t 0 j,0,rho v t⟩ : Verifier.Sets.Opening) ∈ openingLayout v := by
      have ht : t ∈ tables := by cases t <;> decide
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr
        ⟨j,List.mem_range.mpr (by dsimp [j,a]; omega),rfl⟩⟩)
    have e := truth _ (List.mem_map_of_mem mem)
    have off : retained v t 0 j = columnOffset v t 0 k := by
      delta columnOffset
      exact (ite_eq_right (Nat.not_lt.mpr lo)).symm
    simp only [List.drop_zero,lookup,show j+a.views = k from Nat.sub_add_cancel lo,off] at e
    exact e.trans (own_column v g pr t k lo hk r hr).symm
  intro t
  refine ⟨size t,?_⟩
  intro k hk
  by_cases h : (tableData v t).views ≤ k
  · exact own t k hk h
  have lt := Nat.lt_of_not_ge h
  cases t with
  | sb =>
    have h11 : k < 11 := by cases v <;> exact lt
    have mem : (⟨5,k,retained v .sj 0 k,8,6⟩ : Verifier.Sets.Opening) ∈ openingLayout v :=
      List.mem_append_right _ (List.mem_map.mpr ⟨k,List.mem_range.mpr h11,rfl⟩)
    have e := truth _ (List.mem_map_of_mem mem)
    have pt : (r.drop 8).take 6 = (r.take 14).drop 8 := by rw [List.drop_take]
    have off : retained v .sj 0 k = columnOffset v .sj 0 k := by
      delta columnOffset
      simp [show (tableData v .sj).views = 0 by cases v <;> rfl]
    simp only [show 5 = tableId .sb from rfl,lookup,pt,off] at e
    exact e.trans (sb_column v g pr k h11 r hr).symm
  | hd =>
    have he : k < (ownMsg xs .he).length := by
      rw [own_length v hs]
      exact lt.trans_le (by cases v <;> decide +kernel)
    have val : (c .hd).getD k 0 = (c .he).getD k 0 := by
      have lo : k < ((ownMsg xs .he).take (tableData v .hd).views).length := by
        rw [List.length_take]; exact lt_min lt he
      simp only [c,readColumns,List.getD_eq_getElem?_getD,List.getElem?_append_left lo,
        List.getElem?_eq_getElem lo,List.getElem?_eq_getElem he,List.getElem_take]
    have cv := own .he k (he.trans_le (by rw [own_length v hs]; exact Nat.sub_le ..))
      (by rw [show (tableData v .he).views = 0 by cases v <;> rfl]; omega)
    rw [val,cv]
    delta rowEval
    rw [own_column v g pr .he k (by cases v <;> exact Nat.zero_le _)
        (he.trans_le (by rw [own_length v hs]; exact Nat.sub_le ..)) r hr,
        show rho v .he = 0 by cases v <;> rfl,List.take_zero]
    exact (hd_column v g pr k lt r hr).symm
  | rd | zd | xa | sc | sj | he | ah => cases v <;> exact False.elim (Nat.not_lt_zero _ lt)

end
end MldsaGkr.Proof.Protocol.Physical
