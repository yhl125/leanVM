import InnerProver.Fixed.Phase

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open ProductTreeStep (blend quad)
open Finset Polynomial

variable {I : Type} [Fintype I] {n : Nat}

def cubeSum (f : Bits n → E) : E :=
  sumE (List.ofFn (f ∘ (address n).symm))

theorem cubeSum_eq (f : Bits n → E) : cubeSum f = ∑ b, f b := by
  rw [cubeSum, LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum, List.sum_ofFn]
  exact (address n).symm.sum_comp f

def normal (r : E) (b : Bool) : E := if b then r else 1-r

/-- The slope terms are taken directly from the two rows. The coordinate
whose constant the reader reconstructs does not occur in this function. -/
def pairMsg (w : I → E) (r : Fin n → E) (v : Bits (n+1) → I → PairRow E) : List E :=
  let coeff (f : PairRow E → PairRow E → E) :=
    cubeSum fun b => weight r b * ∑ j, w j * f (v (Fin.cons false b) j) (v (Fin.cons true b) j)
  [coeff (fun l h => l.a * (h.b-l.b) + (h.a-l.a) * l.b),
   coeff (fun l h => (h.a-l.a) * (h.b-l.b))]

private theorem recover (r c₀ c₁ c₂ x : E) :
    let q := quad c₀ c₁ c₂
    polyEval [blend r (q.eval 0) (q.eval 1) + r*(c₁+c₂),c₁,c₂] x = q.eval x := by
  intro q
  have eq : blend r (q.eval 0) (q.eval 1) = c₀ + r*(c₁+c₂) := by
    simp [q, quad, blend]
    ring
  rw [eq, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  simp [polyEval, q, quad]
  ring

private theorem pair_read (cs : Commits) (c r a b : E) :
    Follows (fun cs' _ z => cs' = cs ∧ z = [c+r*(a+b),a,b])
      (Script.sendList [a,b]) (sumcheckRoundPoly 3 c (some r)) cs := by
  simp [sumcheckRoundPoly, VerifierProgram.readScalars, VerifierProgram.readScalar,
    VerifierProgram.bind, Follows, Script.sendList, sumE]

theorem pair_step (w : I → E) (r : Fin (n+1) → E) (v : Bits (n+1) → I → PairRow E)
    (cs : Commits) :
    Follows (fun cs' _ coeff => cs' = cs ∧ ∀ x, polyEval coeff x =
      total normal (products w) (Fin.tail r) (bindTable bindPairs x v))
      (Script.sendList (pairMsg w (Fin.tail r) v))
      (sumcheckRoundPoly 3 (total normal (products w) r v) (some (r 0))) cs := by
  let a := fun z : Bits n × I => weight (Fin.tail r) z.1 * w z.2
  let l := fun z : Bits n × I => v (Fin.cons false z.1) z.2
  let h := fun z : Bits n × I => v (Fin.cons true z.1) z.2
  let q := pairPoly a l h
  have ev (x : E) : q.eval x =
      total normal (products w) (Fin.tail r) (bindTable bindPairs x v) := by
    simp only [q, pair_eval, total, weighted, normal, products, Function.comp_apply, bindTable,
      bindPairs, Fintype.sum_prod_type, a, l, h, weight, mul_sum, mul_assoc]
  have start : total normal (products w) r v = blend (r 0) (q.eval 0) (q.eval 1) := by
    rw [total, weighted_cons, ev, ev]
    simp [total, normal, weighted, products, bindTable, bindPairs, PairRow.bind, blend, Fin.tail_def]
  rw [pairMsg]
  refine Follows.mono ?_ _ _ _ (pair_read cs _ _ _ _)
  rintro _ _ _ ⟨rfl, rfl⟩
  refine ⟨rfl, fun x => ?_⟩
  rw [start, ← ev]
  simpa only [q, pairPoly, Fintype.sum_prod_type, a, l, h, mul_sum, mul_assoc,
    cubeSum_eq] using
    recover (r 0) (∑ i, a i * (l i).a * (l i).b)
      (∑ i, a i * ((l i).a * ((h i).b-(l i).b) + ((h i).a-(l i).a) * (l i).b))
      (∑ i, a i * ((h i).a-(l i).a) * ((h i).b-(l i).b)) x

/-- This also applies to the ten normalized slot rounds with unit weights. -/
theorem pack_complete (save : (I → PairRow E) → Cache (I → PairRow E))
    (hs : ∀ v, (save v).read = v)
    (w : I → E) (r : Fin n → E) (v : Bits n → I → PairRow E) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b.1 ∧ b.1.length = n ∧
      a.2 = folded bindPairs (fun i => b.1.getD i.val 0) v ∧ b.2 = products w a.2)
      (phase bindPairs save (pairMsg w) r v)
      (sumcheck (total normal (products w) r v) 3 ((List.ofFn r).map some)) cs :=
  phase_complete bindPairs save hs (pairMsg w) normal (products w) 3 some (pair_step w) r v cs

end MldsaGkr.Prover.Fixed
