import InnerProver.Product.Script
import MldsaGkr.Proof.Protocol.RowLeaves

namespace MldsaGkr.Prover.Rows
open LeanVM.Parameters Finset
open LeanVM.Protocol.Verifier (dot powers)
open Bridge.Records Bridge.ConstraintWiring
open Reduction RowConstraints ProductDescent
open Reduction.ProductTreeStep (mle)
open Reduction.ProductTreeStep.Physical (rowLog)
open MldsaGkr.Verifier (PointClaim)
open Proof.Protocol
set_option maxRecDepth 10000

/-- Exactly the ordered claims in the postcondition of root_complete. -/
abbrev Leaves {p : Nat} (g : Stack (2^p)) (β : E) (cs : List PointClaim) : Prop :=
  List.Forall₂ (fun (t : Kind) (c : PointClaim) =>
    c.1.length = rowLog t + p ∧ c.2 = mle c.1 (leafTable g β t)) kinds cs

theorem leaf_shape {p : Nat} {g : Stack (2^p)} {β : E} {cs : List PointClaim}
    (h : Leaves g β cs) :
    cs.map (fun c => c.1.length) = Verifier.Data.productRhos.map (·+p) := by
  obtain ⟨len, atIndex⟩ := List.forall₂_iff_get.mp h
  change _ = kinds.map (fun t => rowLog t + p)
  apply List.ext_getElem
  · simp [len]
  · intro j hj hk
    simp only [List.length_map] at hj hk
    rw [List.getElem_map, List.getElem_map]
    exact (atIndex j hk hj).1

noncomputable def joint {p : Nat} (g : Stack (2^p)) (β : E) (cs : List PointClaim)
    (τ : List E) (α : E) : Poly E p :=
  row_table_poly (rowPrior β cs) g (fun i => τ.getD i.val 0) α

-- The frozen proof already identifies the padded vertex sum for one PRODUCT tree.
local macro "leafTotal" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.RowLeaves `MldsaGkr.Proof.Protocol.leaf_sum))

private theorem source_claim {p : Nat} (g : Stack (2^p)) (β : E) (cs : List PointClaim)
    (h : Leaves g β cs) (t : Table) (ht : t ∈ sources) :
    let pr := rowPrior (p := p) β cs
    (∑ b, selector t (priorPoint pr t) (Sumcheck.vertex b) * vertexBody pr g b (.leaf t)) =
      pr.claimed t := by
  change t ∈ kinds.map rowTable at ht
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hk
  obtain ⟨len, each⟩ := List.forall₂_iff_zip.mp h
  have hc : j < cs.length := len ▸ hj
  have hm : (kinds[j],cs[j]) ∈ kinds.zip cs :=
    List.mem_iff_getElem.mpr ⟨j, by simp [hj,hc], List.getElem_zip ..⟩
  obtain ⟨pt, val⟩ := Prod.mk.inj (product_row_prior β cs (leaf_shape h) hm)
  dsimp only
  rw [leafTotal β cs g kinds[j], pt, val]
  exact (each hm).2.symm

/-- All 451 Boolean residuals vanish and the six remaining summands have their claimed values. -/
theorem initial_sum {p : Nat} (g : Stack (2^p)) (β : E) (cs : List PointClaim)
    (rows : ∀ i t, CubeRows g i t) (h : Leaves g β cs) (τ : List E) (α : E) :
    remaining (joint g β cs τ α) [] (dim p) = dot ((powers α 457).drop 451) (cs.map Prod.snd) := by
  let pr := rowPrior (p := p) β cs
  have len : cs.length = 6 := (List.forall₂_iff_zip.mp h).1.symm
  rw [remaining_start, joint, ← row_target (p := p) β α cs len, ← sub_eq_zero,
    ← sum_discrepancy, Sumcheck.powers_eval]
  apply sum_eq_zero
  intro j _
  apply mul_eq_zero_of_left
  have mem : item j ∈ items := List.getElem_mem ..
  rw [eval_discrepancy, sub_eq_zero]
  cases e : item j with
  | row t w =>
    rw [e] at mem
    have hw := row_entry mem
    apply sum_eq_zero
    intro b _
    have lt : localRow t b < t.height := by
      rw [← height]
      exact (TerminalDraw.address _ _).isLt
    have ok := row_of_cube g _ t (rows (posIndex b) t) _ lt
    rw [vertex_row pr g b t w hw, (rowAt_iff ..).mp ok w hw]
    exact mul_zero _
  | leaf t =>
    rw [e] at mem
    apply source_claim g β cs h t
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp mem
      obtain ⟨_,_,eq⟩ := List.mem_map.mp hm
      contradiction
    · obtain ⟨_,ht,eq⟩ := List.mem_map.mp mem
      cases eq
      exact ht

end MldsaGkr.Prover.Rows
