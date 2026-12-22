import InnerProver.Product.Script
import LeanVM.Protocol.Whir.Complete.Script

namespace MldsaGkr.Prover.Product

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script)
open VerifierProgram
open MldsaGkr.Verifier (PointClaim productLevels)
open MldsaGkr.Reduction.ProductTreeStep

theorem cache_eq (n : Nat) (a : Table E) : (cache n a).read = a := by
  funext i
  unfold Cache.read cache
  split <;> simp

/-- Recovering the missing constant is an addition, even when r is zero. -/
private theorem normalized (r x : E) (rs : List E) (a b : Table E) :
    polyEval [partialSum (r::rs) a b + r * (honest₁ rs a b + honest₂ rs a b),
      honest₁ rs a b, honest₂ rs a b] x = partialSum rs (fold x a) (fold x b) := by
  have constant (u v w : E) :
      blend r ((quad u v w).eval 0) ((quad u v w).eval 1) + r * (v+w) = u := by
    have h : blend r ((quad u v w).eval 0) ((quad u v w).eval 1) =
        u + r * (v+w) := by simp [quad, blend]; ring
    rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [← honest_eval, ← honest_endpoint, honestPoly, constant]
  simp [polyEval, quad]
  ring

/-- The two tables are folded separately. The reader's running value is their
pointwise product evaluated on the remaining equality coordinates. -/
private theorem rounds_follow (cs : Commits) (rs : List E) (a b : Table E) :
    Follows (fun cs' u v => cs' = cs ∧ u.1 = v.1 ∧ v.1.length = rs.length ∧
      u.2.1 = mle v.1 a ∧ u.2.2 = mle v.1 b ∧ v.2 = u.2.1 * u.2.2)
      (rounds rs a b) (sumcheck (partialSum rs a b) 3 (rs.map some)) cs := by
  induction rs generalizing a b with
  | nil =>
    apply Follows.ret_ret
    simp [partialSum]
  | cons r rs ih =>
    let v := partialSum (r::rs) a b
    have rep : sumcheck v 3 ((r::rs).map some) = (do
        let l ← readScalar
        let q ← readScalar
        let c ← sampleChallenge
        let (x, y) ← sumcheck (polyEval [v + r*(l+q),l,q] c) 3 (rs.map some)
        return (c::x, y)) := by
      simp [sumcheck, sumcheckRoundPoly, readScalars, sumE, VerifierProgram.bind_assoc]
    rw [rounds, rep]
    refine Follows.bind_of (Follows.sendE_readE _ cs) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine Follows.bind_of (Follows.sendE_readE _ _) ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
    rintro _ c _ ⟨rfl, rfl⟩
    simp only [v, normalized, cache_eq]
    refine Follows.bind_of (ih (fold c a) (fold c b)) ?_
    rintro _ ⟨x,l,u⟩ ⟨z,w⟩ ⟨rfl, hx, len, hl, hu, hw⟩
    apply Follows.ret_ret
    exact ⟨rfl, congrArg (c :: ·) hx, by simp [len], by rw [mle_fold]; exact hl,
      by rw [mle_fold]; exact hu, hw⟩

/-- Descending one level uses the product test before drawing the low bit.
The length counts completed descents, including the initial empty sumcheck. -/
theorem descend_follow (cs : Commits) (t : Tree) (a : Table E)
    (ht : ∀ i ≤ t.depth, t.layer i = Physical.node i a)
    (n : Nat) (hn : n ≤ t.depth) (pt : List E) (v : E)
    (hv : v = mle pt (Physical.node n a)) :
    Follows (fun cs' u w => cs' = cs ∧ u = w ∧
        w.1.length = pt.length + n ∧ w.2 = mle w.1 a)
      (descend t n (pt, v)) (productLevels n (pt, v)) cs := by
  induction n generalizing pt v with
  | zero =>
    apply Follows.ret_ret
    simpa using hv
  | succ n ih =>
    rw [descend, productLevels, ht n (by omega)]
    rw [Physical.node_succ] at hv
    subst v
    let child := Physical.node n a
    refine Follows.bind_of (rounds_follow cs pt (lo child) (hi child)) ?_
    rintro cs₁ ⟨x,l,u⟩ ⟨z,w⟩ ⟨rfl, hx, len, hl, hu, hw⟩
    dsimp only at hx len hl hu hw
    subst z w
    refine Follows.bind_of (Follows.sendE_readE l cs₁) ?_
    rintro cs₂ _ _ ⟨rfl, rfl⟩
    refine Follows.bind_of (Follows.sendE_readE u cs₂) ?_
    rintro cs₃ _ _ ⟨rfl, rfl⟩
    simp only [require, ite_true, VerifierProgram.bind_eq, VerifierProgram.ret_bind]
    refine Follows.bind_of (Follows.sampleE_sampleE cs₃) ?_
    rintro cs₄ y _ ⟨rfl, rfl⟩
    rw [show pt.length + (n+1) = (y::x).length + n by simp only [List.length_cons]; omega]
    apply ih (by omega)
    rw [mle_cons, blend_wire, hl, hu]

end MldsaGkr.Prover.Product
