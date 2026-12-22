import InnerProver.Product.Descent
import MldsaGkr.Proof.Protocol.Product

namespace MldsaGkr.Prover

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction ProductTreeStep
open MldsaGkr.Reduction.ProductTreeStep.Physical (rowLog)
open MldsaGkr.Verifier (PointClaim pinE_embed productLevels)
open MldsaGkr.Proof.Protocol (leafTable)

namespace Product

private theorem node_parent (i : Nat) (a : Table E) :
    Physical.node i (parent a) = Physical.node (i+1) a := by
  induction i with
  | zero => rw [Physical.node_succ, Physical.node_zero, Physical.node_zero]
  | succ i ih => rw [Physical.node_succ, ih, ← Physical.node_succ]

private theorem layers_get (n i : Nat) (a : Table E) (h : i ≤ n) :
    (layers n a).getD i (fun _ => 1) = Physical.node i a := by
  induction i generalizing n a with
  | zero => cases n <;> rw [layers, List.getD_cons_zero, Physical.node_zero]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [layers, List.getD_cons_succ, cache_eq, ih n _ (by omega), node_parent]

variable {p : Nat} (g : Stack (2^p)) (β : E)

private theorem tree_layer (k : Kind) (i : Nat) (hi : i ≤ (tree g β k).depth) :
    (tree g β k).layer i = Physical.node i (leafTable g β k) := by
  simp only [Tree.layer, tree, List.getElem?_toArray]
  exact layers_get _ _ _ hi

private theorem root_eval (k : Kind) :
    (tree g β k).root = (ProductShift.product pinE_embed (Bridge.PhysicalProducts.words g k)).eval β := by
  rw [Tree.root, tree_layer g β k _ le_rfl, ← Physical.root_eq]
  change Physical.node (rowLog k + p) (leafTable g β k) 0 = _
  rw [Nat.add_comm]
  rfl

theorem balance (eqs : ProductShift.TaggedEqual g) :
    let roots := (kinds.map (tree g β)).map Tree.root
    prodE (roots.take 3) = prodE (roots.drop 3) := by
  obtain ⟨xa, sc, hd⟩ := eqs
  let r := fun k => (tree g β k).root
  have pair (k l : Kind) (h : Bridge.PhysicalProducts.words g k = Bridge.PhysicalProducts.words g l) :
      r k = r l := by
    unfold r
    rw [root_eval, root_eval, h]
  change prodE [r .xa, r .sc, r .hd] = prodE [r .ah, r .sj, r .rd]
  rw [pair _ _ xa, pair _ _ sc, pair _ _ hd]

private theorem one_follow (k : Kind) (cs : Commits) :
    let t := tree g β k
    Follows (fun cs' u w => cs' = cs ∧ u = w ∧
        w.1.length = rowLog k + p ∧ w.2 = mle w.1 (leafTable g β k))
      (descend t t.depth ([], t.root)) (productLevels (rowLog k + p) ([], t.root)) cs := by
  let t := tree g β k
  have hv : t.root = mle [] (Physical.node t.depth (leafTable g β k)) := by
    rw [mle_nil, ← tree_layer g β k _ le_rfl]
    rfl
  have td : (tree g β k).depth = rowLog k + p := rfl
  simpa only [List.length_nil, Nat.zero_add, t, td] using
    descend_follow cs t (leafTable g β k) (tree_layer g β k) t.depth le_rfl [] t.root hv

/-- Zip in the verifier's order. Each result stays paired with its physical table. -/
theorem walk_follow (ks : List Kind) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a = b ∧
        List.Forall₂ (fun (k : Kind) (c : PointClaim) =>
          c.1.length = rowLog k + p ∧ c.2 = mle c.1 (leafTable g β k)) ks b)
      (walk (ks.map (tree g β)))
      (((ks.map rowLog).zip ((ks.map (tree g β)).map Tree.root)).mapM
        fun (rho,v) => productLevels (rho+p) ([],v)) cs := by
  induction ks with
  | nil =>
    apply Follows.ret_ret
    exact ⟨rfl, rfl, .nil⟩
  | cons k ks ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, walk]
    refine Follows.bind_of (one_follow g β k cs) ?_
    rintro _ _ _ ⟨rfl, rfl, hc⟩
    refine Follows.bind_of ih ?_
    rintro _ _ _ ⟨rfl, rfl, hcs⟩
    exact Follows.ret_ret ⟨rfl, rfl, .cons hc hcs⟩

end Product

theorem product_complete (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 24) (g : Stack (2 ^ p))
    (eqs : MldsaGkr.Reduction.ProductShift.TaggedEqual g) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a = b ∧
      List.Forall₂ (fun (t : Kind) (c : MldsaGkr.Verifier.PointClaim) =>
        c.1.length = rowLog t + p ∧
        c.2 = mle c.1 (MldsaGkr.Proof.Protocol.leafTable g b.1 t)) kinds b.2)
      (productScript p g) (MldsaGkr.Verifier.productFrag p) cs := by
  -- The physical equalities already include the tags. Descent is uniform in p.
  have _profile : 4 ≤ p ∧ p ≤ 24 := ⟨lo, hi⟩
  open VerifierProgram in
    unfold productScript Verifier.productFrag
    simp only [grindingBits, grindProofOfWork, ite_true, VerifierProgram.ret_bind, VerifierProgram.bind_eq]
    refine Follows.bind_of (Follows.sampleE_sampleE cs) ?_
    rintro cs₁ β _ ⟨rfl, rfl⟩
    let roots := (kinds.map (Product.tree g β)).map Product.Tree.root
    refine Follows.bind_of (Follows.sendList_readN cs₁ roots) ?_
    rintro cs₂ _ _ ⟨rfl, rfl⟩
    simp only [require, roots, Product.balance g β eqs, ite_true, VerifierProgram.ret_bind]
    refine Follows.bind_of (Product.walk_follow g β kinds cs₂) ?_
    rintro _ _ _ ⟨rfl, rfl, claims⟩
    exact Follows.ret_ret ⟨rfl, rfl, claims⟩

end MldsaGkr.Prover
