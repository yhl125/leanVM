import MldsaGkr.Proof.Protocol.RowLeaves
import MldsaGkr.Proof.Protocol.Physical.Emit
import MldsaGkr.Proof.Protocol.Physical.LeafPoint
import MldsaGkr.Proof.Protocol.Physical.RowChallenges
import MldsaGkr.Proof.Protocol.Physical.RowCube

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction ProductDescent
open Row
open RowConstraints (Item)
open Verifier.Sets (rho params)
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)

open MldsaGkr.Bridge.Sets (Stack position)
open LeanVM.Parameters LeanVM.Protocol.Compile Finset
noncomputable section

variable (v : Variant)
private theorem leaf_sum {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (t : Tree) :
    let pr := rowPrior v (p := p) β cs
    let r := rowTable t
    (∑ b, selector v r (priorPoint v pr r) (Sumcheck.vertex b) * vertexBody v pr g b (.leaf r)) =
      ProductTreeStep.mle (leafPoint v pr r) (leafTable (params v) g β t) := by
  dsimp only
  let r := rowTable t
  let pr := rowPrior v (p := p) β cs
  have len : 2^(rho v r) = 2^Reduction.Sets.rowLog (params v) t := by cases v <;> cases t <;> rfl
  refine (Finset.sum_congr rfl (fun b _ => ?_)).trans (row_mle v r (priorPoint v pr r) (leafTable (params v) g β t))
  apply congrArg (_ * ·)
  rw [vertex_factor]
  have lt : localRow v r b < 2^Reduction.Sets.rowLog (params v) t := len ▸ (TerminalDraw.address (rho v r) (b ∘ low v r)).isLt
  exact (len ▸ leafTable_at (params v) g β t (posIndex v b) (localRow v r b) lt).symm

/-- A false PRODUCT leaf gives a nonzero constant coefficient of the actual row constraints batch. -/
theorem leaf_discrepancy {p} (β : E) (cs : List PointClaim) (g : Stack (2^p))
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos v).map (·+p))
    (bad : ∃ u ∈ ProductDescent.tables.zip cs, leafWrong (params v) g β u) :
    let pr := rowPrior v (p := p) β cs
    ∃ j, discrepancy v pr g (item v j) ≠ 0 ∧ (discrepancy v pr g (item v j)).totalDegree ≤ dim v p := by
  dsimp only
  obtain ⟨⟨t,x⟩,hm,hw⟩ := bad
  let pr := rowPrior v (p := p) β cs
  let r := rowTable t
  have mem : Item.leaf r ∈ items v := List.mem_append_right _ (List.mem_map.mpr
    ⟨r,by cases t <;> decide,rfl⟩)
  obtain ⟨j,same⟩ : ∃ j, item v j = Item.leaf r := find_item (item_count v) mem
  refine ⟨j,?_⟩
  rw [same]
  obtain ⟨pt,val⟩ := Prod.mk.inj (product_row_prior v β cs shape hm)
  change leafPoint v pr r = x.1 at pt
  change pr.claimed r = x.2 at val
  change x.2 ≠ ProductTreeStep.mle x.1 (leafTable (params v) g β t) at hw
  change (MvPolynomial.C ((_ : E) - pr.claimed r) : Poly v E p) ≠ 0 ∧ _
  rw [leaf_sum v β cs g t,pt,val]
  exact ⟨by simpa only [ne_eq,MvPolynomial.C_eq_zero,sub_eq_zero] using Ne.symm hw,
    by simp only [discrepancy,MvPolynomial.totalDegree_C,Nat.zero_le]⟩

/-- After physical PRODUCT, row constraints's initial draw and every quartic leave either a carried
    relation failure or an incorrect terminal evaluation. -/
def rowAfterProductSpec (p : Params) (hp : Wide p) {d : Nat} (hd : d ≤ 23) (β : E)
    (cs : List PointClaim) (g : Stack (2^d)) (carry : Prop)
    (shape : cs.map (fun c => c.1.length) = (Verifier.Sets.Data.productRhos (variant p hp)).map (·+d)) :
    Spec (rowChallenges (variant p hp) d cs)
      (fun _ => carry ∨ (∃ i, ¬ Reduction.Sets.Cubes p (position g i)) ∨
        ∃ u ∈ ProductDescent.tables.zip cs, leafWrong p g β u)
      (fun (τ,α,r,c) _ => τ.length = Row.dim (variant p hp) d ∧ r.length = Row.dim (variant p hp) d ∧
        (carry ∨ c ≠ MvPolynomial.eval (fun i => r.getD i.val 0)
          (row_table_poly (variant p hp) (rowPrior (variant p hp) β cs) g (fun i => τ.getD i.val 0) α))) εmsg (rowLead p hp d) 0 := by
  have len : cs.length = 6 := by simpa only [List.length_map,show (Verifier.Sets.Data.productRhos (variant p hp)).length = 6 by rcases hp with rfl|rfl <;> rfl] using congrArg List.length shape
  exact (rowChallengesSpecAll p hp hd g β cs len carry).mono
    (fun _ h => h.imp_right (fun d => d.imp_right (fun e => leaf_discrepancy (variant p hp) β cs g shape (by simpa only [params_variant] using e))))
    (fun _ _ h => h) le_rfl le_rfl le_rfl

end
end MldsaGkr.Proof.Protocol.Physical
