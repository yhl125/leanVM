import MldsaGkr.Reduction.LinearConsistency.Rounds
import MldsaGkr.Bridge.Sets.Stack

namespace MldsaGkr.Proof.Protocol.Physical.Linear
open MldsaGkr.Bridge.Sets (Stack)
open MldsaGkr.Reduction.TerminalDraw (Bits address weight)
open MldsaGkr.Reduction.FixedProjection (bitE)
open MldsaGkr.Reduction.Sumcheck
open Finset MvPolynomial
noncomputable section
open scoped Classical

abbrev wordDim (p : ℕ) := 17 + p
abbrev roundCount (p : ℕ) := 6 + wordDim p

open MldsaGkr.Reduction.LinearConsistency (lowPart highPart low_append high_append combineSlices)

variable {E : Type*} [Field E] {p : ℕ}

def sliceBit (g : Stack (2^p)) (k : Fin 64) (a : Bits (wordDim p)) : E :=
  let atWord := (address _ a).cast (by simp [wordDim, pow_add, Nat.mul_comm])
  bitE ((g atWord).getLsbD k.val)

def bitTable (g : Stack (2^p)) (b : Bits (roundCount p)) : E :=
  sliceBit g (address 6 (lowPart b)) (highPart b)

/-- Ω is the public bit coefficient table after the joint draw. The other
factor is the multilinear extension of the concrete, interleaved stack. -/
def productPoly (g : Stack (2^p)) (Ω : Bits (roundCount p) → E) :=
  interpolate id Ω * interpolate id (bitTable g)

theorem product_at (g : Stack (2^p)) (Ω : Bits (roundCount p) → E) (b : Bits (roundCount p)) :
    eval (vertex b) (productPoly g Ω) = Ω b * bitTable g b := by
  simp [productPoly, interpolate_at]

def slice (g : Stack (2^p)) (a : Fin (wordDim p) → E) (k : Fin 64) :=
  eval a (interpolate id (sliceBit g k))

theorem stack_eval (g : Stack (2^p)) (r : Fin (roundCount p) → E) :
    eval r (interpolate id (bitTable g)) = combineSlices (lowPart r) (slice g (highPart r)) := by
  rw [eval_interpolate]
  simp only [Function.comp_id]
  rw [← (Fin.appendEquiv 6 (wordDim p)).sum_comp]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro z _
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, bitTable, low_append, high_append, slice,
    eval_interpolate, Function.comp_id, mul_sum]
  apply sum_congr rfl
  intro a _
  have hw : weight r (Fin.append z a) = weight (lowPart r) z * weight (highPart r) a := by
    unfold weight
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rfl
  rw [hw]
  ring

end
end MldsaGkr.Proof.Protocol.Physical.Linear
