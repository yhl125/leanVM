import MldsaGkr.Proof.Protocol.RowColumns
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints Sumcheck TerminalDraw
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.MatrixRows MldsaGkr.Bridge.Records
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
noncomputable section

private theorem drop_low_sum (a b : List E) (f : Nat → E) :
    (∑ j ∈ range (2^(a++b).length), eqAt (a++b) j * f (j/2^a.length)) =
      ∑ j ∈ range (2^b.length), eqAt b j * f j := by
  induction a with
  | nil => simp
  | cons x a ih =>
    rw [List.cons_append,List.length_cons,sum_cube_succ,←ih]
    apply sum_congr rfl
    intro j _
    have even : 2*j%2 = 0 := by lia
    have odd : (2*j+1)%2 = 1 := by lia
    have e : 2*j/2 = j := by lia
    have o : (2*j+1)/2 = j := by lia
    simp only [eqAt_cons,even,odd,zero_ne_one,ite_false,ite_true,List.length_cons,pow_succ',
      ←Nat.div_div_eq_div_mul,e,o,←add_mul,←add_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero,one_mul]

theorem compact_drop {p} (a b pos : List E) (f : Fin (2^p) → Nat → E) :
    compactEval (a++b) pos (fun i j => f i (j/2^a.length)) = compactEval b pos f := by
  unfold compactEval
  simp only [drop_low_sum]

theorem row_points {p} (r : List E) (hl : r.length = dim p) (t : ConstraintTable) :
    List.ofFn (fun i => r.getD (low (p := p) t i).val 0) = r.take (rho t) ∧
    List.ofFn (fun i : Fin p => r.getD (i.natAdd 14).val 0) = r.drop 14 := by
  have bound := rho_le t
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

theorem wire_column {p} (g : Stack (2^p)) (pr : Prior E p) (t : ConstraintTable) (k : Nat)
    (r : List E) (hl : r.length = dim p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed pr g t (.wire (.inl k))) =
      compactEval (r.take (rho t)) (r.drop 14)
        (fun i j => FixedProjection.bitE (if k < t.primary+t.gates then column g i t j k else false)) := by
  unfold committed
  change MvPolynomial.eval _ (interpolate id (fun b =>
    (fun i j => FixedProjection.bitE (if k < t.primary+t.gates then column g i t j k else false))
      (posIndex b) (localRow t b))) = _
  have he := row_interpolate t (fun j => r.getD j.val 0)
    (fun i j => FixedProjection.bitE (if k < t.primary+t.gates then column g i t j k else false))
  rw [(row_points r hl t).1,(row_points r hl t).2] at he
  exact he

private theorem own_offset (t : ConstraintTable) (j k : Nat) (hk : (tableData t).views ≤ k) :
    columnOffset t j k = columnOffset t 0 k + j := by
  cases t <;> simp only [columnOffset] <;> try lia
  · change 11 ≤ k at hk
    simp [Nat.not_lt.mpr hk]
  · change 32 ≤ k at hk
    simp [Nat.not_lt.mpr hk]

theorem own_column {p} (g : Stack (2^p)) (pr : Prior E p) (t : ConstraintTable) (k : Nat)
    (hk : (tableData t).views ≤ k) (hb : k < t.primary+t.gates) (r : List E) (hl : r.length = dim p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed pr g t (.wire (.inl k))) =
      openingValue g ⟨columnOffset t 0 k,r.take (rho t),r.drop 14,0⟩ := by
  rw [wire_column g pr t k r hl]
  simp only [hb,ite_true,column,openingValue]
  apply congrArg (compactEval _ _)
  funext i j
  exact congrArg (fun a => FixedProjection.bitE (plane g i a)) (own_offset t j k hk)

theorem sb_column {p} (g : Stack (2^p)) (pr : Prior E p) (k : Nat) (hk : k < 11)
    (r : List E) (hl : r.length = dim p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed pr g .sb (.wire (.inl k))) =
      openingValue g ⟨columnOffset .sj 0 k,(r.take 14).drop 8,r.drop 14,0⟩ := by
  let pt := r.take 14
  let a := pt.take 8
  let b := pt.drop 8
  have al : a.length = 8 := by simp [a,pt,hl,dim]
  have valid : k < Table.sb.primary + Table.sb.gates := by change k < 13+11; lia
  rw [wire_column g pr .sb k r hl]
  simp only [valid,ite_true,column,columnOffset,hk,show rho .sb = 14 by decide,
    openingValue,Nat.add_zero]
  let f := fun (i : Fin (2^p)) (j : Nat) => (FixedProjection.bitE (plane g i (Table.sj.base+64*k+j)) : E)
  have e := compact_drop a b (r.drop 14) f
  rw [al,List.take_append_drop] at e
  exact e

theorem hd_column {p} (g : Stack (2^p)) (pr : Prior E p) (k : Nat) (hk : k < 32)
    (r : List E) (hl : r.length = dim p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed pr g .hd (.wire (.inl k))) =
      openingValue g ⟨columnOffset .he 0 k,[],r.drop 14,0⟩ := by
  let a := r.take 7
  have valid : k < Table.hd.primary + Table.hd.gates := by change k < 48+65; lia
  rw [wire_column g pr .hd k r hl]
  simp only [valid,ite_true,column,columnOffset,hk,show rho .hd = 7 by decide,openingValue,
    Nat.add_zero,show Table.he.height = 1 by decide,one_mul]
  let f := fun (i : Fin (2^p)) (_ : Nat) => (FixedProjection.bitE (plane g i (Table.he.base+k)) : E)
  have e := compact_drop a [] (r.drop 14) f
  simp only [List.append_nil] at e
  unfold compactEval at e ⊢
  simp only [List.length_nil,pow_zero,Finset.sum_range_one,eqAt_nil,one_mul,Nat.add_zero] at e ⊢
  exact e

end
end MldsaGkr.Proof.Protocol

