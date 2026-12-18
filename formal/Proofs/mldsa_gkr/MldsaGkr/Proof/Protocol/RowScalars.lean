import MldsaGkr.Proof.Protocol.RowSelector
import MldsaGkr.Proof.Protocol.RowForms
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.Records
open LeanVM.Parameters LeanVM.Protocol.Verifier Finset
noncomputable section
def rowEval {p : Nat} (pr : Prior E p) (g : Stack (2^p)) (r : List E) : Inputs E :=
  fun t k => MvPolynomial.eval (fun j => r.getD j.val 0) (committed pr g t k)

def columnOK {p : Nat} (pr : Prior E p) (g : Stack (2^p)) (r : List E)
    (cs : ConstraintTable → List E) :=
  ∀ t, (cs t).length = (tableData t).columns ∧ ∀ k < t.primary+t.gates,
    (cs t).getD k 0 = rowEval pr g r t (.wire (.inl k))

private theorem wire_congr (t : ConstraintTable) (w : Wire) (hw : w.inRange t = true)
    (f g : Nat ⊕ Nat → E)
    (hc : ∀ k < t.primary+t.gates, f (.inl k) = g (.inl k))
    (hu : ∀ k < extraCols t, f (.inr k) = g (.inr k)) : w.form.value f = w.form.value g := by
  induction w with
  | zero => rfl
  | col k => simpa [Wire.form,RowConstraints.Form.value] using hc k (of_decide_eq_true hw)
  | pub k =>
    have ht : k < extraCols t := by cases t <;> simp_all [extraCols,Wire.inRange]
    simpa [Wire.form,RowConstraints.Form.value] using hu k ht
  | xor a b ia ib | prod a b ia ib =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hw
    simp only [Wire.form,RowConstraints.Form.value_add,RowConstraints.Form.value_mul,ia ha,ib hb]
  | flip a ih => simp only [Wire.form,RowConstraints.Form.value_add,RowConstraints.Form.value,ih hw,
      Finset.sum_empty,add_zero]

private theorem wire_eq {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (r : List E)
    (hl : r.length = dim p) (cols : ConstraintTable → List E) (ok : columnOK (Protocol.rowPrior β cs) g r cols)
    (t : ConstraintTable) (w : Wire) (hw : w.inRange t = true) :
    let pub := publicCols t (r.take (rho t))
    w.form.value (columnValues (cols t) pub) =
      w.form.value (fun k => rowEval (Protocol.rowPrior β cs) g r t (.wire k)) := by
  apply wire_congr t w hw
  · exact (ok t).2
  · intro k hk
    exact (public_wire β cs g t r hl k hk).symm

theorem executable_rows {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (r : List E)
    (hl : r.length = dim p) (cols : ConstraintTable → List E) (ok : columnOK (Protocol.rowPrior β cs) g r cols)
    (t : ConstraintTable) :
    programConstraints (tableData t) (cols t) (publicCols t (r.take (rho t))) =
      (entries t).map (fun w => body (basisImage (Protocol.rowPrior (p := p) β cs))
        (rowEval (Protocol.rowPrior β cs) g r) (.row t w)) := by
  rw [constraints_eq t _ _ (ok t).1]
  exact List.map_congr_left fun w hw => wire_eq β cs g r hl cols ok t w (entry_in_range t w hw)

set_option maxHeartbeats 900000 in
theorem executable_leaf {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (r : List E)
    (hl : r.length = dim p) (cols : ConstraintTable → List E) (ok : columnOK (Protocol.rowPrior β cs) g r cols)
    (t : ConstraintTable) (ht : t ∈ sources) :
    programLeaf t (cols t) (publicCols t (r.take (rho t))) (posWord (r.drop 14)) β =
      body (basisImage (Protocol.rowPrior (p := p) β cs)) (rowEval (Protocol.rowPrior β cs) g r) (.leaf t) := by
  let pr := Protocol.rowPrior (p := p) β cs
  let pub := publicCols t (r.take (rho t))
  let ev := rowEval pr g r t
  have B (i : Nat) : basisImage pr i = eOfNat (2^i) := rfl
  obtain ⟨hm,hτ⟩ := public_leaf β cs g t r hl
  change ev .mask = pub.getD (pub.length-2) 0 at hm
  change ev .tag = β + pub.getD (pub.length-1) 0 + posWord (r.drop 14) at hτ
  obtain ⟨hg,parts⟩ := Bool.and_eq_true_iff.mp (leaf_inputs_in_range t)
  rw [rowLeaf_eq _ ht _ _ (ok t).1]
  change 1 + pub.getD (pub.length-2) 0 * (gate t).form.value (columnValues (cols t) pub) *
    (1 + (β + pub.getD (pub.length-1) 0 + posWord (r.drop 14)) + _) =
    1 + ev .mask * (gate t).form.value (fun k => ev (.wire k)) * (1 + ev .tag + _)
  rw [hm,hτ,wire_eq β cs g r hl cols ok t _ hg]
  apply congrArg (fun v => 1 + pub.getD (pub.length-2) 0 * (gate t).form.value (fun k => ev (.wire k)) *
    (1 + (β + pub.getD (pub.length-1) 0 + posWord (r.drop 14)) + v))
  apply sum_congr rfl
  intro j _
  let v := (privateParts t)[j.val]
  change eOfNat (2^v.1) * v.2.form.value (columnValues (cols t) pub) =
    basisImage pr v.1 * v.2.form.value (fun k => ev (.wire k))
  rw [B]
  exact congrArg (_ * ·) (wire_eq β cs g r hl cols ok t _ (List.all_eq_true.mp (of_decide_eq_true parts)
    v (List.getElem_mem ..)))

end
end MldsaGkr.Proof.Protocol

