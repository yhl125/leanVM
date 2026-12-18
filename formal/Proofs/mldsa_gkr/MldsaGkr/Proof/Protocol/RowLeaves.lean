import MldsaGkr.Proof.Protocol.Emit
import MldsaGkr.Proof.Protocol.LeafPoint
import MldsaGkr.Proof.Protocol.RowChallenges
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints ProductDescent
open MldsaGkr.Bridge.Records (Stack)
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
noncomputable section

private theorem leaf_sum {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (t : Tree) :
    let pr := Protocol.rowPrior (p := p) β cs
    let r := rowTable t
    (∑ b, selector r (priorPoint pr r) (Sumcheck.vertex b) * vertexBody pr g b (.leaf r)) =
      ProductTreeStep.mle (leafPoint pr r) (leafTable g β t) := by
  dsimp only
  let r := rowTable t
  let pr := Protocol.rowPrior (p := p) β cs
  have len : 2^(rho r) = t.size := by cases t <;> decide
  refine (Finset.sum_congr rfl (fun b _ => ?_)).trans (row_mle r (priorPoint pr r) (leafTable g β t))
  apply congrArg (_ * ·)
  rw [vertex_factor]
  have lt : localRow r b < t.size := len ▸ (TerminalDraw.address (rho r) (b ∘ low r)).isLt
  exact (len ▸ leafTable_at g β t (posIndex b) (localRow r b) lt).symm

/-- A false PRODUCT leaf gives a nonzero constant coefficient of the actual row constraints batch. -/
theorem leaf_discrepancy {p} (β : E) (cs : List PointClaim) (g : Stack (2^p))
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p))
    (bad : ∃ v ∈ ProductDescent.tables.zip cs, leafWrong g β v) :
    let pr := Protocol.rowPrior (p := p) β cs
    ∃ j, discrepancy pr g (item j) ≠ 0 ∧ (discrepancy pr g (item j)).totalDegree ≤ dim p := by
  dsimp only
  obtain ⟨⟨t,x⟩,hm,hw⟩ := bad
  let pr := Protocol.rowPrior (p := p) β cs
  let r := rowTable t
  have mem : Item.leaf r ∈ items := List.mem_append_right _ (List.mem_map.mpr
    ⟨r,by cases t <;> decide,rfl⟩)
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
  let j : Fin (batchDegree+1) := ⟨i.val,by simpa [batch_degree_value,item_count] using i.isLt⟩
  have same : item j = Item.leaf r := hi
  refine ⟨j,?_⟩
  rw [same]
  obtain ⟨pt,val⟩ := Prod.mk.inj (product_row_prior β cs shape hm)
  change leafPoint pr r = x.1 at pt
  change pr.claimed r = x.2 at val
  change x.2 ≠ ProductTreeStep.mle x.1 (leafTable g β t) at hw
  change (MvPolynomial.C ((_ : E) - pr.claimed r) : Poly E p) ≠ 0 ∧ _
  rw [leaf_sum β cs g t,pt,val]
  exact ⟨by simpa only [ne_eq,MvPolynomial.C_eq_zero,sub_eq_zero] using Ne.symm hw,
    by simp only [discrepancy,MvPolynomial.totalDegree_C,Nat.zero_le]⟩

/-- After physical PRODUCT, row constraints's initial draw and every quartic leave either a carried
    relation failure or an incorrect terminal evaluation. -/
def rowAfterProductSpec {p : Nat} (hp : p ≤ 53) (β : E)
    (cs : List PointClaim) (g : Stack (2^p)) (carry : Prop)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p)) :
    Spec (rowChallenges p cs)
      (fun _ => carry ∨ (∃ i t, ¬ MldsaGkr.Bridge.ConstraintWiring.CubeRows g i t) ∨
        ∃ v ∈ ProductDescent.tables.zip cs, leafWrong g β v)
      (fun (τ,α,r,c) _ => τ.length = 14+p ∧ r.length = 14+p ∧
        (carry ∨ c ≠ MvPolynomial.eval (fun i => r.getD i.val 0)
          (row_table_poly (Protocol.rowPrior β cs) g (fun i => τ.getD i.val 0) α))) εmsg (rowLead p) 0 := by
  have len : cs.length = 6 := by simpa only [List.length_map,show Data.productRhos.length = 6 by decide] using congrArg List.length shape
  exact (rowChallengesSpecAll hp g β cs len carry).mono
    (fun _ h => h.imp_right (fun d => d.imp_right (leaf_discrepancy β cs g shape)))
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end MldsaGkr.Proof.Protocol

