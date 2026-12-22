import InnerProver.Rows.Lines
import MldsaGkr.Proof.Protocol.OpenShapes

namespace MldsaGkr.Prover.Rows
open LeanVM.Parameters
open Bridge.Records Bridge.ConstraintWiring Reduction RowConstraints
open MldsaGkr.Verifier (tableData RowOpening)
open Proof.Protocol

def retained (s : Grid) : List (List E) :=
  Verifier.tables.map fun t => (columns s t).drop (tableData t).views

/-- The omitted .sb prefix consists of .sj planes evaluated at the high six row bits. -/
def extra (s : Grid) : List E :=
  (columns s .sb).take 11

/-- Exact ordered list, including the common point from which both kinds of
address are formed. The value of each entry is tied to its own plane base. -/
def Openings {p : Nat} (g : Stack (2^p)) (os : List RowOpening) : Prop :=
  openingShape p os ∧ (∀ o ∈ os, o.value = openingValue g o) ∧
    ∃ r xs sb, r.length = dim p ∧ OwnShape xs ∧ sb.length = 11 ∧ os = reportedOpen r xs sb

theorem message_shape {p : Nat} {g : Stack (2^p)} {r : List E} {s : Grid}
    (h : Valid g r s) (hr : r.length = dim p) :
    OwnShape (retained s) ∧ (extra s).length = 11 := by
  constructor
  · rw [OwnShape, retained, show Verifier.Data.rowTemplates = Verifier.tables.map tableData by rfl]
    simp only [List.map_map, Function.comp_def, List.length_drop, columns_eq h hr, wires_length]
  · rw [extra, List.length_take, columns_eq h hr, wires_length]
    decide

private theorem column_read {p : Nat} {g : Stack (2^p)} {r : List E} {s : Grid}
    (h : Valid g r s) (hr : r.length = dim p) (pr : Prior E p) (t : Table) (k : Nat)
    (hk : k < (columns s t).length) :
    (columns s t)[k] = MvPolynomial.eval (fun j => r.getD j.val 0)
      (committed pr g t (.wire (.inl k))) := by
  rw [← List.getD_eq_getElem _ 0 hk, columns_eq h hr]
  rw [columns_eq h hr, wires_length, (widths t).2] at hk
  exact (wires_ok g pr r hr t).2 k hk

theorem message_truth {p : Nat} {g : Stack (2^p)} {r : List E} {s : Grid}
    (h : Valid g r s) (hr : r.length = dim p) :
    ∀ o ∈ reportedOpen r (retained s) (extra s), o.value = openingValue g o := by
  let pr := rowPrior (p := p) 0 []
  intro o ho
  simp only [reportedOpen, List.mem_append, List.mem_flatMap, List.mem_map] at ho
  rcases ho with ⟨⟨t,vs⟩,hv,⟨v,j⟩,hj,rfl⟩ | ⟨⟨v,j⟩,hj,rfl⟩
  · rw [retained, ← List.map_prod_left_eq_zip] at hv
    obtain ⟨t,_,he⟩ := List.mem_map.mp hv
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨_,lt,eq⟩ := List.mem_zipIdx hj
    simp only [Nat.zero_add, Nat.sub_zero] at lt eq
    rw [List.getElem_drop] at eq
    rw [eq]
    have bound : (tableData t).views+j < (columns s t).length := by
      rw [List.length_drop] at lt
      omega
    have hb := bound
    rw [columns_eq h hr, wires_length, (widths t).2] at hb
    exact (column_read h hr pr t _ bound).trans (own_column g pr t _ (Nat.le_add_right ..) hb r hr)
  · obtain ⟨_,lt,eq⟩ := List.mem_zipIdx hj
    simp only [Nat.zero_add, Nat.sub_zero, extra, List.length_take] at lt eq
    rw [List.getElem_take] at eq
    rw [eq]
    exact (column_read h hr pr .sb j (lt_min_iff.mp lt).2).trans
      (sb_column g pr j (lt_min_iff.mp lt).1 r hr)

local macro "reportedShape" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.OpenShapes `MldsaGkr.Proof.Protocol.report_shape))

theorem openings_true {p : Nat} {g : Stack (2^p)} {r : List E} {s : Grid}
    (h : Valid g r s) (hr : r.length = dim p) :
    Openings g (reportedOpen r (retained s) (extra s)) := by
  obtain ⟨hs,hb⟩ := message_shape h hr
  exact ⟨reportedShape r hr _ _ hs hb, message_truth h hr, r, _, _, hr, hs, hb, rfl⟩

end MldsaGkr.Prover.Rows
