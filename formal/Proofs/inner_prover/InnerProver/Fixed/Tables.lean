import InnerProver.Fixed.Projection
import InnerProver.Fixed.Cubic

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

variable {k width live : Nat}

def savePairs (v : Terms live → PairRow E) : Cache (Terms live → PairRow E) :=
  let z := Vector.ofFn fun j => v (j,false)
  let xy := Vector.ofFn fun j => v (j,true)
  ⟨fun j => if j.2 then xy.get j.1 else z.get j.1⟩

theorem savePairs_eq (v : Terms live → PairRow E) : (savePairs v).read = v := by
  funext ⟨j,b⟩
  cases b <;> simp only [savePairs, Vector.get_ofFn, Bool.false_eq_true, ite_false, ite_true]

def vector {n : Nat} (xs : List E) : Cache (Fin n → E) :=
  let a := xs.toArray
  ⟨fun i => a.getD i.val 0⟩

theorem vector_ofFn {n : Nat} (f : Fin n → E) : (vector (List.ofFn f)).read = f := by
  funext i
  simp only [vector, List.getD_toArray, read_ofFn]

private def evalMask (μ : Lane → E) (m : Nat) : E :=
  ∑ i, if m.testBit i.val then μ i else 0

private theorem evalMask_eq (ts : List (Fin width)) (B : Predecessor k width) (v : Pack k)
    (s : E) : evalMask (laneWeight s) (mask ts B v) = packedForm ts B s v := by
  simp only [evalMask, mask_bit, packedForm, atPoint, operand, bitE, ite_mul, one_mul, zero_mul]

/-- Both product terms are materialized from the same three operand masks. -/
def packTable (m : Masks k live) (s : E) : Cache (Bits k → Terms live → PairRow E) :=
  let μ := keccakInstanceWeights s
  let κ := sumE μ
  let eval := evalMask (vector μ).read
  let tab := Vector.ofFn fun v => savePairs fun j =>
    let g := m v j.1
    if j.2 then ⟨eval g.2.1, eval g.2.2⟩ else ⟨κ, eval g.1⟩
  ⟨fun b => (tab.get (address k b)).read⟩

theorem packTable_eq (L : Fin live → Gate width) (B : Predecessor k width) (s : E) :
    (packTable (masks L B).read s).read = packRows L B s := by
  funext b j
  simp only [packTable, Vector.get_ofFn, savePairs_eq, masks, gadget_laneWeights,
    LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum, List.sum_ofFn, kappa,
    vector_ofFn, evalMask_eq, packRows]

/-- Read the folded operands without recomputing physical columns. -/
def gather (a : Fin live → E) (v : Terms live → PairRow E)
    (b : Bits (Nat.clog 2 live)) : PositionRow E :=
  let j := address _ b
  ⟨weightAt a j, (v (j,false)).b, (v (j,true)).a, (v (j,true)).b⟩

theorem gather_eq (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) :
    gather a (folded bindPairs r (packRows L B s)) = localRows L B s r a := by
  let v := packRows L B s
  have A (j : Terms live) := folded_linear bindPairs (fun t => (t j).a) (fun _ _ _ => rfl) r v
  have D (j : Terms live) := folded_linear bindPairs (fun t => (t j).b) (fun _ _ _ => rfl) r v
  funext b
  change gather a (folded bindPairs r v) b = _
  simp only [gather, A, D, v, packRows, ite_true, Bool.false_eq_true, ite_false,
    folded_form, localRows]

-- Proof/Protocol/FixedLayer keeps pack_initial and pack_to_position private.
-- Recover both boundary equalities from Reduction/GadgetLayer/Fixed.
theorem pack_start_eq (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) :
    total normal (products (packWeights a)) r (packRows L B s) = (honest L B r a).eval s :=
  pack_start L B s r a (fun _ => ⟨0,0,0⟩)

theorem pack_end_eq (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) :
    products (packWeights a) (folded bindPairs r (packRows L B s)) =
      ∑ b, gateValue (kappa s) (localRows L B s r a b) := by
  simpa only [truth, weighted, Cubic.coord, Finset.prod_const_one, one_mul, Function.comp_apply]
    using pack_finish L B s r a (fun _ => ⟨0,0,0,0⟩)

theorem position_end_eq (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (a : Fin live → E) (u : Local live → E) :
    folded PositionRow.bind u (localRows L B s r a) =
      ⟨localWeight a u, actual L B s r u 0, actual L B s r u 1, actual L B s r u 2⟩ := by
  let v := localRows L B s r a
  let z := folded PositionRow.bind u v
  change z = _
  rw [show z = (⟨z.w,z.z,z.x,z.y⟩ : PositionRow E) from rfl]
  unfold z
  rw [folded_linear PositionRow.bind PositionRow.w (fun _ _ _ => rfl),
      folded_linear PositionRow.bind PositionRow.z (fun _ _ _ => rfl),
      folded_linear PositionRow.bind PositionRow.x (fun _ _ _ => rfl),
      folded_linear PositionRow.bind PositionRow.y (fun _ _ _ => rfl)]
  rfl

end MldsaGkr.Prover.Fixed
