import MldsaGkr.Proof.Protocol.Product
import MldsaGkr.Proof.Protocol.RowCube
import MldsaGkr.Proof.Protocol.ReturnShapes
namespace MldsaGkr.Proof.Protocol

variable {β : Type}

variable {α : Type}
open MldsaGkr.Reduction ProductDescent ProductTreeStep
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Bridge.PhysicalProducts
open LeanVM.Parameters MldsaGkr.Verifier
noncomputable section

private theorem flattened_at (xs : List α) (m : Nat) (f : α → List β) (len : ∀ x ∈ xs, (f x).length = m)
    (j i : Nat) (hj : j < xs.length) (hi : i < m) :
    (xs.flatMap f)[i+m*j]? = (f xs[j])[i]? := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    have hm := len x List.mem_cons_self
    rw [List.flatMap_cons]
    cases j with
    | zero => simp only [Nat.mul_zero,Nat.add_zero,List.getElem_cons_zero]
              exact List.getElem?_append_left (hm ▸ hi)
    | succ j =>
      have off : m ≤ i+m*(j+1) := by rw [Nat.mul_succ]; lia
      rw [List.getElem?_append_right (hm ▸ off),hm,show i+m*(j+1)-m = i+m*j by rw [Nat.mul_succ]; lia]
      exact ih (fun a ha => len a (List.mem_cons_of_mem _ ha)) j (by simpa using hj)

theorem leafTable_at {p} (g : Stack (2^p)) (β : E) (t : Tree) (i : Fin (2^p)) (v : Nat) (hv : v < t.size) :
    leafTable g β t (v+t.size*i.val) = Physical.factor pinE_embed β (emit g i t v) := by
  unfold leafTable Physical.leaves Physical.entries
  rw [List.getElem?_map,flattened_at (List.finRange (2^p)) t.size _ (by simp) i.val v (by simp) hv]
  simp [List.getElem?_map,List.getElem?_range hv]

private theorem shape_at {p : Nat} {cs : List PointClaim}
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p))
    {t : Tree} {x : PointClaim} (hm : (t,x) ∈ ProductDescent.tables.zip cs) :
    cs.getD (RowConstraints.sources.idxOf (rowTable t)) ([],0) = x ∧ x.1.length = RowConstraints.rho (rowTable t)+p := by
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hm
  have j6 : j < 6 := (List.length_zip ▸ hj).trans_le (Nat.min_le_left ..)
  have hjt : j < ProductDescent.tables.length := j6
  have hjc : j < cs.length := (List.length_zip ▸ hj).trans_le (Nat.min_le_right ..)
  rw [List.getElem_zip] at he
  cases he
  have align : ∀ k : Fin 6, RowConstraints.sources.idxOf (rowTable ProductDescent.tables[k.val]) = k.val ∧
    Data.productRhos[k.val] = RowConstraints.rho (rowTable ProductDescent.tables[k.val]) := by decide
  obtain ⟨eq,ht⟩ := align ⟨j,j6⟩
  constructor
  · rw [eq,List.getD_eq_getElem _ _ hjc]
  · have at' := congrArg (fun l : List Nat => l[j]?) shape
    simpa only [List.getElem?_map,List.getElem?_eq_getElem hjc,List.getElem?_eq_getElem
      (show j < Data.productRhos.length from j6),Option.map_some,Option.some.injEq,ht] using at'

local macro "priorCompact" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.ProductDescent `MldsaGkr.Reduction.ProductDescent.compact_prior))
local macro "regroup" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.ProductDescent `MldsaGkr.Reduction.ProductDescent.split_point))

theorem product_row_prior {p} (β : E) (cs : List PointClaim)
    (shape : cs.map (fun c => c.1.length) = Data.productRhos.map (·+p)) {t : Tree} {x : PointClaim}
    (hm : (t,x) ∈ ProductDescent.tables.zip cs) :
    let pr := Protocol.rowPrior (p := p) β cs
    (leafPoint pr (rowTable t), pr.claimed (rowTable t)) = x := by
  obtain ⟨idx,len⟩ := shape_at shape hm
  dsimp only
  rw [priorCompact]
  dsimp only [Protocol.rowPrior]
  rw [idx]
  exact Prod.ext (regroup x.1 _ _ len) rfl

end
end MldsaGkr.Proof.Protocol

