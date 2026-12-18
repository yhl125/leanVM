import MldsaGkr.Reduction.RowConstraints.Rounds

namespace MldsaGkr.Reduction.LinearConsistency
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction.TerminalDraw (Bits address weight)
open MldsaGkr.Reduction.FixedProjection (bitE)
open MldsaGkr.Reduction.Sumcheck
open Finset MvPolynomial
noncomputable section
open scoped Classical

abbrev wordDim (p : ℕ) := 16 + p
abbrev roundCount (p : ℕ) := 6 + wordDim p
def roundDegree := 1 + 1

variable {E : Type*} [Field E] {p : ℕ}

def lowPart {α : Type*} {k n : ℕ} (a : Fin (k+n) → α) := fun i : Fin k => a (i.castAdd n)
def highPart {α : Type*} {k n : ℕ} (a : Fin (k+n) → α) := fun i : Fin n => a (i.natAdd k)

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

def quadratic (c c₀ c₂ : E) := powers ![c₀, c+c₂, c₂]

private theorem quadratic_endpoints [CharP E 2] (c a b : E) :
    (quadratic c a b).eval 0 + (quadratic c a b).eval 1 = c := by
  simp [quadratic, powers_eval, Fin.sum_univ_succ, add_left_comm, add_comm,
    CharTwo.add_self_eq_zero]

theorem linearConsistency_round_bad_le [CharP E 2] [Fintype E] [DecidableEq E] (g : Stack (2^p))
    (Ω : Bits (roundCount p) → E) (i : Fin (roundCount p)) (pre : Fin i.val → E)
    (c c₀ c₂ : E) (wrong : let Q := RowConstraints.honestRound (productPoly g Ω) i pre
      c ≠ Q.eval 0 + Q.eval 1) :
    (univ.filter (fun r => (quadratic c c₀ c₂).eval r =
      (RowConstraints.honestRound (productPoly g Ω) i pre).eval r)).card ≤ roundDegree := by
  apply RowConstraints.honest_round_bad_le wrong (quadratic_endpoints ..) (powers_degree _)
  exact (degreeOf_mul_le ..).trans (Nat.add_le_add (RowConstraints.degree_interpolate_one ..)
    (RowConstraints.degree_interpolate_one ..))

def slice (g : Stack (2^p)) (a : Fin (wordDim p) → E) (k : Fin 64) :=
  eval a (interpolate id (sliceBit g k))

def combineSlices (z : Fin 6 → E) (vals : Fin 64 → E) :=
  ∑ b : Bits 6, weight z b * vals (address 6 b)

theorem low_append {k n} (l : Bits k) (h : Bits n) : lowPart (Fin.append l h) = l :=
  funext (Fin.append_left l h)
theorem high_append {k n} (l : Bits k) (h : Bits n) : highPart (Fin.append l h) = h :=
  funext (Fin.append_right l h)

private theorem stack_eval (g : Stack (2^p)) (r : Fin (roundCount p) → E) :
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
end MldsaGkr.Reduction.LinearConsistency
