import MldsaGkr.Reduction.GadgetLayer.Selection

namespace MldsaGkr.Reduction.GadgetLayer
open Finset TerminalDraw FixedProjection
noncomputable section
variable {E : Type*} [Field E] {h t width : ℕ}

abbrev High (h t : ℕ) := h+(10+t)

def packedIndex (h t : ℕ) : (Bits t × SelectionHandoff.Slot × Bits h) ≃ Pack (High h t) :=
  (Equiv.prodAssoc ..).symm.trans <| (Equiv.prodComm ..).trans <|
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..)).trans <|
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr (address 10).symm
      (Equiv.refl _)).trans (Fin.appendEquiv 10 t))).trans <|
    (Fin.appendEquiv h (10+t)).trans (address _)

def flatPoint (p : SelectionHandoff.Pack E h t) := Fin.append p.sigHigh (Fin.append p.slot p.member)

def segments (r : Fin (High h t) → E) : SelectionHandoff.Pack E h t :=
  let a := (Fin.appendEquiv h (10+t)).symm r
  let b := (Fin.appendEquiv 10 t).symm a.2
  ⟨a.1,b.1,b.2⟩

omit [Field E] in
theorem constraintRows_segments (r : Fin (High h t) → E) : flatPoint (segments r) = r := by
  let outer := Fin.appendEquiv (α := E) h (10+t)
  let inner := Fin.appendEquiv (α := E) 10 t
  change outer ((outer.symm r).1, inner (inner.symm (outer.symm r).2)) = r
  rw [inner.apply_symm_apply, Prod.mk.eta, outer.apply_symm_apply]

def rows (B : Predecessor (High h t) 227) : SelectionHandoff.Rows h t :=
  fun mem s g i m => B (packedIndex h t (mem,s,g)) i m

private theorem column_segments (B : Predecessor (High h t) width) (μ : Lane → E)
    (p : SelectionHandoff.Pack E h t) (j : Fin width) :
    column B μ (flatPoint p) j = ∑ mem, ∑ s, ∑ g,
      SelectionHandoff.packWeight p mem s g * ∑ i, bitE (B (packedIndex h t (mem,s,g)) i j) * μ i := by
  unfold column
  rw [← (packedIndex h t).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro mem _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro g _
  apply congrArg (· * _)
  change packEq _ (address _ _) = _
  exact pack_eq_weight _ _

private theorem lane_bit (b : Bool) (x : E) : bitE b * x = if b then x else 0 := by
  cases b <;> simp

theorem handoff_scalar (B : Predecessor (High h t) 227) (a : SelectionHandoff.Pred → E)
    (μ : Lane → E) (p : SelectionHandoff.Pack E h t) :
    scalar B μ (flatPoint p) a = SelectionHandoff.evaluate (rows B) a μ p := by
  simp only [scalar, column_segments, SelectionHandoff.evaluate, SelectionHandoff.lanes, rows, lane_bit]
  rfl

def formAt (s : SelectionHandoff.Slot) (j : SelectionHandoff.Output) :=
  ((MldsaGkr.Bridge.Gadget.binForms (MldsaGkr.Bridge.Gadget.orderIndex s))[j.val]?).getD []

def fourth (B : Predecessor (High h t) 227) : Predecessor (High h t) 234 :=
  fun v i j => _root_.Gadget.Netlist.parity (readRow (B v i)) (formAt ((packedIndex h t).symm v).2.1 j)

variable [CharP E 2]

private theorem parity_count (v : Fin width → Bool) (ts : List ℕ) :
    bitE (_root_.Gadget.Netlist.parity (readRow v) ts) =
      ∑ m, (ts.count m.val : E) * bitE (v m) := by
  induction ts with
  | nil => simp [_root_.Gadget.Netlist.parity]
  | cons j ts ih =>
    change bitE (readRow v j ^^ _root_.Gadget.Netlist.parity (readRow v) ts) = _
    rw [bitE_xor, ih]
    simp only [List.count_cons, Nat.cast_add, add_mul, sum_add_distrib]
    by_cases hj : j < width
    · let q : Fin width := ⟨j,hj⟩
      have eq (m : Fin width) : (j == m.val) = decide (m = q) := by
        apply Bool.eq_iff_iff.mpr
        simp only [beq_iff_eq, decide_eq_true_eq, Fin.ext_iff, q]
        exact eq_comm
      simp [eq, readRow, hj, q, ite_mul, add_comm, apply_ite Nat.cast]
    · have ne (m : Fin width) : (j == m.val) = false := by simp; lia
      simp [ne, readRow, hj]

theorem fourth_start (B : Predecessor (High h t) 227) (a : SelectionHandoff.Output → E)
    (μ : Lane → E) (p : SelectionHandoff.Pack E h t) :
    scalar (fourth B) μ (flatPoint p) a = selectionStart a (rows B) μ p := by
  have eq (mem : Bits t) (s : SelectionHandoff.Slot) (g : Bits h) :
      SelectionHandoff.packWeight p mem s g = weight p.member mem * SelectionHandoff.eqSlot p.slot s * weight p.sigHigh g := by
    unfold SelectionHandoff.packWeight SelectionHandoff.eqSlot weight
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [Fin.prod_univ_add (a := 10) (b := t)]
    simp only [Fin.append_left, Fin.append_right]
    ac_rfl
  simp only [scalar, column_segments, fourth, Equiv.symm_apply_apply, parity_count,
    selectionStart, SelectionHandoff.slotWeights, SelectionHandoff.coefficient, SelectionHandoff.contract, SelectionHandoff.lanes, rows, eq,
    ← CharP.cast_eq_mod E 2, sum_mul, mul_sum, formAt]
  conv_lhs =>
    arg 2; ext j
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  conv_lhs =>
    arg 2; ext j; arg 2; ext mem; arg 2; ext g; rw [sum_comm]
  conv_lhs =>
    arg 2; ext j; arg 2; ext mem; rw [sum_comm]
  conv_lhs =>
    arg 2; ext j; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  conv_rhs => arg 2; ext mem; arg 2; ext g; rw [sum_comm]
  conv_rhs => arg 2; ext mem; rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro mem _
  apply sum_congr rfl; intro g _
  apply sum_congr rfl; intro i _
  by_cases hb : B (packedIndex h t (mem,s,g)) i m = true <;> simp [hb, bitE]
  ac_rfl

end
end MldsaGkr.Reduction.GadgetLayer
