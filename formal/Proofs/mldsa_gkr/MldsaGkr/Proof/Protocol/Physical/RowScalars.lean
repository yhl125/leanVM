import MldsaGkr.Proof.Protocol.Physical.RowSelector

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable PointClaim)
open Verifier.Sets (rho sources rowLeaf tableData constraints)
open MldsaGkr.Reduction
open Reduction.RowConstraints (Item Wire Inputs)
open Bridge.Sets (Stack)
open Row
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
open LeanVM.Protocol.EndToEnd.Front
noncomputable section
set_option maxRecDepth 20000
variable (v : Variant)

def rowEval {p : Nat} (pr : Prior v E p) (g : Stack (2^p)) (r : List E) : Inputs E :=
  fun t k => MvPolynomial.eval (fun j => r.getD j.val 0) (committed v pr g t k)

def columnOK {p : Nat} (pr : Prior v E p) (g : Stack (2^p)) (r : List E)
    (cs : ConstraintTable → List E) :=
  ∀ t, (cs t).length = (tableData v t).columns ∧ ∀ k < (tableData v t).columns,
    (cs t).getD k 0 = rowEval v pr g r t (.wire (.inl k))

private theorem wire_congr (t : ConstraintTable) (w : Wire) (hw : inRange v t w = true)
    (f g : Nat ⊕ Nat → E)
    (hc : ∀ k < (tableData v t).columns, f (.inl k) = g (.inl k))
    (hu : ∀ k < extraCols t, f (.inr k) = g (.inr k)) : w.form.value f = w.form.value g := by
  induction w with
  | zero => rfl
  | col k => simpa [Wire.form,RowConstraints.Form.value] using hc k (by rw [columns]; exact of_decide_eq_true hw)
  | pub k =>
    have ht : k < extraCols t := by cases t <;> simp_all [extraCols,inRange]
    simpa [Wire.form,RowConstraints.Form.value] using hu k ht
  | xor a b ia ib | prod a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hw
    simp only [Wire.form,RowConstraints.Form.value_add,RowConstraints.Form.value_mul,ia ha,ib hb]
  | flip a ih => simp only [Wire.form,RowConstraints.Form.value_add,RowConstraints.Form.value,ih hw,
      Finset.sum_empty,add_zero]

private theorem wire_eq {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (r : List E)
    (hl : r.length = dim v p) (cols : ConstraintTable → List E) (ok : columnOK v (rowPrior v β cs) g r cols)
    (t : ConstraintTable) (w : Wire) (hw : inRange v t w = true) :
    let pub := publicCols v t (r.take (rho v t))
    w.form.value (columnValues (cols t) pub) =
      w.form.value (fun k => rowEval v (rowPrior v β cs) g r t (.wire k)) := by
  apply wire_congr v t w hw
  · exact (ok t).2
  · intro k hk
    exact (public_wire v β cs g t r hl k hk).symm

theorem executable_rows {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (r : List E)
    (hl : r.length = dim v p) (cols : ConstraintTable → List E) (ok : columnOK v (rowPrior v β cs) g r cols)
    (t : ConstraintTable) :
    constraints (tableData v t) (cols t) (publicCols v t (r.take (rho v t))) =
      (entries v t).map (fun w => body v (basisImage v (rowPrior v (p := p) β cs))
        (rowEval v (rowPrior v β cs) g r) (.row t w)) := by
  rw [constraints_eq v t _ _ (ok t).1]
  exact List.map_congr_left fun w hw => wire_eq v β cs g r hl cols ok t w (entry_in_range v t w hw)

set_option maxHeartbeats 900000 in
theorem executable_leaf {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (r : List E)
    (hl : r.length = dim v p) (cols : ConstraintTable → List E) (ok : columnOK v (rowPrior v β cs) g r cols)
    (t : ConstraintTable) (ht : t ∈ sources) :
    rowLeaf v t (cols t) (publicCols v t (r.take (rho v t))) (posWord (r.drop (layout v).rowLog)) β =
      body v (basisImage v (rowPrior v (p := p) β cs)) (rowEval v (rowPrior v β cs) g r) (.leaf t) := by
  let pr := rowPrior v (p := p) β cs
  let pub := publicCols v t (r.take (rho v t))
  let ev := rowEval v pr g r t
  have B (i : Nat) : basisImage v pr i = eOfNat (2^i) := rfl
  obtain ⟨hm,hτ⟩ := public_leaf v β cs g t r hl
  change ev .mask = pub.getD (pub.length-2) 0 at hm
  change ev .tag = β + pub.getD (pub.length-1) 0 + posWord (r.drop (layout v).rowLog) at hτ
  obtain ⟨hg,parts⟩ := Bool.and_eq_true_iff.mp (leaf_inputs_in_range v t)
  rw [rowLeaf_eq v _ ht _ _ (ok t).1]
  change 1 + pub.getD (pub.length-2) 0 * (gate v t).form.value (columnValues (cols t) pub) *
    (1 + (β + pub.getD (pub.length-1) 0 + posWord (r.drop (layout v).rowLog)) + _) =
    1 + ev .mask * (gate v t).form.value (fun k => ev (.wire k)) * (1 + ev .tag + _)
  rw [hm,hτ,wire_eq v β cs g r hl cols ok t _ hg]
  apply congrArg (fun s => 1 + pub.getD (pub.length-2) 0 * (gate v t).form.value (fun k => ev (.wire k)) *
    (1 + (β + pub.getD (pub.length-1) 0 + posWord (r.drop (layout v).rowLog)) + s))
  apply sum_congr rfl
  intro j _
  let part := (privateParts v t)[j.val]
  change eOfNat (2^part.1) * part.2.form.value (columnValues (cols t) pub) =
    basisImage v pr part.1 * part.2.form.value (fun k => ev (.wire k))
  rw [B]
  exact congrArg (_ * ·) (wire_eq v β cs g r hl cols ok t _ (List.all_eq_true.mp (of_decide_eq_true parts)
    part (List.getElem_mem ..)))

end
end MldsaGkr.Proof.Protocol.Physical
