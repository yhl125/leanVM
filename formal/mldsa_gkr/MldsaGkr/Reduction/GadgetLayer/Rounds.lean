import MldsaGkr.Reduction.ProductTreeStep.Round
import MldsaGkr.Reduction.Sumcheck
import MldsaGkr.Reduction.FixedProjection

namespace MldsaGkr.Reduction.GadgetLayer
open Finset Polynomial TerminalDraw
open ProductTreeStep (blend line quad received)
noncomputable section
variable {E : Type*} [Field E]

inductive Move | embedding | pack | position | operand | selection

def Move.numerator : Move → Nat
  | .embedding => 23+23
  | .pack | .selection => 1+(1+1)
  | .position => 1+(1+1)
  | .operand => 3-1

/-- Sparse products of pairs of independently interpolated columns. The index
can include both the linear (constant times z) and the x times y terms. -/
structure PairRow (R : Type*) where
  a : R
  b : R

structure PositionRow (R : Type*) where
  w : R
  z : R
  x : R
  y : R

def PairRow.bind (t : E) (l h : PairRow E) : PairRow E :=
  ⟨blend t l.a h.a, blend t l.b h.b⟩

def PositionRow.bind (t : E) (l h : PositionRow E) : PositionRow E :=
  ⟨blend t l.w h.w, blend t l.z h.z, blend t l.x h.x, blend t l.y h.y⟩

def ordinary [CharP E 2] (c c₀ c₂ c₃ : E) : E[X] :=
  quad c₀ (c+c₂+c₃) c₂ + C c₃ * X^3

theorem ordinary_endpoint [CharP E 2] (c c₀ c₂ c₃ : E) :
    (ordinary c c₀ c₂ c₃).eval 0 + (ordinary c c₀ c₂ c₃).eval 1 = c := by
  simp [ordinary, quad, add_left_comm, add_comm, CharTwo.add_self_eq_zero]

variable {I : Type*} [Fintype I]

/-- Evaluate the sum of weighted products at one partially bound coordinate. -/
def pairPoly (w : I → E) (l h : I → PairRow E) : E[X] :=
  quad (∑ i, w i * (l i).a * (l i).b)
    (∑ i, w i * ((l i).a * ((h i).b-(l i).b) + ((h i).a-(l i).a) * (l i).b))
    (∑ i, w i * ((h i).a-(l i).a) * ((h i).b-(l i).b))

theorem pair_eval (w : I → E) (l h : I → PairRow E) (t : E) :
    (pairPoly w l h).eval t =
      ∑ i, w i * ((l i).bind t (h i)).a * ((l i).bind t (h i)).b := by
  simp only [pairPoly, quad, eval_add, eval_C, eval_mul, eval_X, eval_pow, sum_mul,
    ← sum_add_distrib, PairRow.bind, blend]
  apply sum_congr rfl
  intro i _
  ring

/-- The known pack equality is removed before evaluating the received cofactor.
Here i ranges over the remaining pack vertices and weighted gate products. -/
theorem pack_round_bad_le [CharP E 2] [Fintype E] [DecidableEq E]
    (w : I → E) (l h : I → PairRow E) (c r c₁ c₂ : E)
    (wrong : c ≠ blend r ((pairPoly w l h).eval 0) ((pairPoly w l h).eval 1)) :
    (ProductTreeStep.agreeing (received c r c₁ c₂) (pairPoly w l h)).card ≤ Move.pack.numerator :=
  ProductTreeStep.normalized_quad_escape _ _ _ _ _ _ _ wrong

def posPoly (κ : E) (l h : I → PositionRow E) : E[X] :=
  ∑ i, line (l i).w (h i).w * (C κ * line (l i).z (h i).z +
    line (l i).x (h i).x * line (l i).y (h i).y)

theorem pos_eval (κ : E) (l h : I → PositionRow E) (t : E) :
    (posPoly κ l h).eval t = ∑ i, let u := PositionRow.bind t (l i) (h i)
      u.w * (κ*u.z + u.x*u.y) := by
  simp [posPoly, eval_finsetSum, ProductTreeStep.line_eval, PositionRow.bind]

theorem position_round_bad_le [CharP E 2] (κ : E) (l h : I → PositionRow E)
    (c c₀ c₂ c₃ : E) (wrong : c ≠ (posPoly κ l h).eval 0 + (posPoly κ l h).eval 1) :
    (Sumcheck.agreement (ordinary c c₀ c₂ c₃) (posPoly κ l h)).card ≤ Move.position.numerator := by
  change _ ≤ 3
  apply Sumcheck.round_bad_le
  · exact fun e => wrong (e ▸ (ordinary_endpoint c c₀ c₂ c₃).symm)
  · unfold ordinary quad
    compute_degree
  · apply natDegree_sum_le_of_forall_le
    intro i _
    unfold line
    compute_degree

def batch (v : Fin 3 → E) (β : E) := (Sumcheck.powers v).eval β

theorem operand_beta_bad_le (κ w c : E) (t actual : Fin 3 → E)
    (pass : w * (κ*t 0 + t 1*t 2) = c)
    (wrong : c ≠ w * (κ*actual 0 + actual 1*actual 2)) :
    (Sumcheck.agreement (Sumcheck.powers t) (Sumcheck.powers actual)).card ≤ Move.operand.numerator := by
  apply Sumcheck.round_bad_le _ (Sumcheck.powers_degree _) (Sumcheck.powers_degree _)
  intro e
  have h : t = actual := funext fun i => by
    rw [← Sumcheck.powers_coeff t i, e, Sumcheck.powers_coeff]
  exact wrong (h ▸ pass.symm)

end
end MldsaGkr.Reduction.GadgetLayer
