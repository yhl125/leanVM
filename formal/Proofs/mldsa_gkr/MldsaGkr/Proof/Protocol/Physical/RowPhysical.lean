import MldsaGkr.Proof.Protocol.Physical.RowColumns
import MldsaGkr.Proof.Protocol.Physical.RowPolynomial
import MldsaGkr.Proof.Protocol.RowPhysical

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable PointClaim)
open Verifier.Sets (rho tableData columnOffset retained)
open MldsaGkr.Reduction Sumcheck TerminalDraw
open Bridge.Sets (Stack position bitAt)
open Row
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
noncomputable section
variable (v : Variant)

theorem row_points {p} (r : List E) (hl : r.length = dim v p) (t : ConstraintTable) :
    List.ofFn (fun i => r.getD (low v (p := p) t i).val 0) = r.take (rho v t) ∧
    List.ofFn (fun i : Fin p => r.getD (i.natAdd (layout v).rowLog).val 0) = r.drop (layout v).rowLog := by
  have bound := rho_le v t
  unfold dim at hl
  constructor
  · apply List.ext_getElem
    · simp [hl]; lia
    · intro i hi hj
      simp only [List.getElem_ofFn,low,List.getElem_take]
      exact List.getD_eq_getElem r _ (by simp only [List.length_take] at hj; lia)
  · apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      simp only [List.getElem_ofFn,Fin.val_natAdd,List.getElem_drop]
      exact List.getD_eq_getElem r _ (by simp only [List.length_drop] at hj; lia)

theorem wire_column {p} (g : Stack (2^p)) (pr : Prior v E p) (t : ConstraintTable) (k : Nat)
    (r : List E) (hl : r.length = dim v p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed v pr g t (.wire (.inl k))) =
      compactEval (r.take (rho v t)) (r.drop (layout v).rowLog)
        (fun i j => FixedProjection.bitE (if k < (tableData v t).columns then column v (position g i) t j k else false)) := by
  unfold committed
  change MvPolynomial.eval _ (interpolate id (fun b =>
    (fun i j => FixedProjection.bitE (if k < (tableData v t).columns then column v (position g i) t j k else false))
      (posIndex v b) (localRow v t b))) = _
  have he := row_interpolate v t (fun j => r.getD j.val 0)
    (fun i j => FixedProjection.bitE (if k < (tableData v t).columns then column v (position g i) t j k else false))
  rw [(row_points v r hl t).1,(row_points v r hl t).2] at he
  exact he

private theorem own_offset (t : ConstraintTable) (j k : Nat) (hk : (tableData v t).views ≤ k) :
    columnOffset v t j k = columnOffset v t 0 k + j := by
  delta columnOffset retained
  simp only [ite_eq_right (Nat.not_lt.mpr hk),Nat.add_zero]

theorem own_column {p} (g : Stack (2^p)) (pr : Prior v E p) (t : ConstraintTable) (k : Nat)
    (hk : (tableData v t).views ≤ k) (hb : k < (tableData v t).columns) (r : List E) (hl : r.length = dim v p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed v pr g t (.wire (.inl k))) =
      openingValue g ⟨columnOffset v t 0 k,r.take (rho v t),r.drop (layout v).rowLog,0⟩ := by
  rw [wire_column v g pr t k r hl]
  simp only [hb,ite_true,column,openingValue]
  apply congrArg (compactEval _ _)
  funext i j
  exact congrArg (fun a => FixedProjection.bitE (bitAt (position g i) a)) (own_offset v t j k hk)

theorem sb_column {p} (g : Stack (2^p)) (pr : Prior v E p) (k : Nat) (hk : k < 11)
    (r : List E) (hl : r.length = dim v p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed v pr g .sb (.wire (.inl k))) =
      openingValue g ⟨columnOffset v .sj 0 k,(r.take 14).drop 8,r.drop (layout v).rowLog,0⟩ := by
  let pt := r.take 14
  let a := pt.take 8
  let b := pt.drop 8
  have al : a.length = 8 := by
    have le := rho_le v .sb
    rw [show rho v .sb = 14 by cases v <;> rfl] at le
    simp [a,pt,hl,dim]
    omega
  have valid : k < (tableData v .sb).columns := by cases v <;> change k < 24 <;> omega
  have share (j : Nat) : columnOffset v .sb j k = columnOffset v .sj 0 k + j/256 := by
    delta columnOffset retained
    simp only [show (tableData v .sb).views = 11 by cases v <;> rfl,
      show (tableData v .sj).views = 0 by cases v <;> rfl, hk, ite_true, Nat.not_lt_zero,
      ite_false,Nat.sub_zero,Nat.add_zero]
  rw [wire_column v g pr .sb k r hl]
  simp only [valid,ite_true,column,share,show rho v .sb = 14 by cases v <;> rfl,openingValue]
  let f := fun (i : Fin (2^p)) (j : Nat) =>
    (FixedProjection.bitE (bitAt (position g i) (columnOffset v .sj 0 k+j)) : E)
  have e := compact_drop a b (r.drop (layout v).rowLog) f
  rw [al,List.take_append_drop] at e
  exact e

theorem hd_column {p} (g : Stack (2^p)) (pr : Prior v E p) (k : Nat) (hk : k < (tableData v .hd).views)
    (r : List E) (hl : r.length = dim v p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed v pr g .hd (.wire (.inl k))) =
      openingValue g ⟨columnOffset v .he 0 k,[],r.drop (layout v).rowLog,0⟩ := by
  have valid : k < (tableData v .hd).columns := hk.trans_le (by cases v <;> decide +kernel)
  have share (j : Nat) : columnOffset v .hd j k = columnOffset v .he 0 k := by
    delta columnOffset retained
    simp [hk,show (tableData v .he).views = 0 by cases v <;> rfl]
  rw [wire_column v g pr .hd k r hl]
  simp only [valid,ite_true,column,share,openingValue]
  let f := fun (i : Fin (2^p)) (_ : Nat) =>
    (FixedProjection.bitE (bitAt (position g i) (columnOffset v .he 0 k)) : E)
  have e := compact_drop (r.take (rho v .hd)) [] (r.drop (layout v).rowLog) f
  simp only [List.append_nil] at e
  delta compactEval at e ⊢
  simp only [List.length_nil,pow_zero,Finset.sum_range_one,eqAt_nil,one_mul,Nat.add_zero] at e ⊢
  exact e

end
end MldsaGkr.Proof.Protocol.Physical
