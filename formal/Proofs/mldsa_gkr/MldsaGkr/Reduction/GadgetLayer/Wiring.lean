import MldsaGkr.Reduction.GadgetLayer.Phases

namespace MldsaGkr.Reduction.GadgetLayer
open Finset Polynomial TerminalDraw FixedProjection
noncomputable section
variable {E : Type*} [Field E] {k width live : ℕ}

theorem slot_bits (v : Pack k) (i : Fin k) :
    (address k).symm v i = v.val.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  change (⟨v.val / 2^i.val % 2, _⟩ == (1 : Fin 2)) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, Fin.ext_iff]
  rfl

theorem pack_eq_weight (r : Fin k → E) (b : Bits k) :
    packEq r (address k b) = weight r b := by
  simp only [packEq, weight, ← slot_bits, Equiv.symm_apply_apply]

def column (B : Predecessor k width) (μ : Lane → E) (r : Fin k → E) (j : Fin width) :=
  ∑ v, packEq r v * ∑ i, bitE (B v i j) * μ i

def scalar (B : Predecessor k width) (μ : Lane → E) (r : Fin k → E) (a : Fin width → E) :=
  ∑ j, a j * column B μ r j

theorem scalar_output (L : Fin live → Gate width) (B : Predecessor k width)
    (μ : Lane → E) (r : Fin k → E) (a : Fin live → E) :
    scalar (fun v i j => output (L j) B v i) μ r a = incoming L B r a μ := by
  simp only [scalar, column, incoming, mul_sum]
  conv_rhs => rw [sum_comm]; arg 2; ext v; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ac_rfl

def incidence (ts : List (Fin width)) (t : Fin width) : E := (ts.count t : E)

theorem taps_linear [CharP E 2] (ts : List (Fin width)) (B : Predecessor k width)
    (v : Pack k) (i : Lane) :
    (bitE (taps ts B v i) : E) = ∑ t, incidence ts t * bitE (B v i t) := by
  induction ts with
  | nil => simp [incidence, taps, bitE]
  | cons j ts ih =>
    change bitE (B v i j ^^ taps ts B v i) = _
    rw [bitE_xor, ih]
    simp [incidence, List.count_cons, add_mul, sum_add_distrib, ite_mul, add_comm]

def packedForm (ts : List (Fin width)) (B : Predecessor k width) (s : E) (v : Pack k) :=
  atPoint s (operand ts B v)

theorem folded_form [CharP E 2] (ts : List (Fin width)) (B : Predecessor k width)
    (s : E) (r : Fin k → E) :
    (∑ b, weight r b * packedForm ts B s (address k b)) =
      ∑ t, incidence ts t * column B (laneWeight s) r t := by
  simp_rw [← pack_eq_weight]
  rw [(address k).sum_comp (fun v => packEq r v * packedForm ts B s v)]
  simp only [packedForm, atPoint, operand, taps_linear, column, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  ac_rfl

def tapList (g : Gate width) : Fin 3 → List (Fin width) := ![g.z, g.x, g.y]

def transpose (L : Fin live → Gate width) (u : Fin (Nat.clog 2 live) → E)
    (d : Fin 3) (t : Fin width) :=
  ∑ b, weight u b * incidence (tapList (gateAt L (address _ b)) d) t

def newWeights (L : Fin live → Gate width) (u : Fin (Nat.clog 2 live) → E) (β : E) :=
  fun t => batch (fun d => transpose L u d t) β

def actual (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (u : Fin (Nat.clog 2 live) → E) (d : Fin 3) :=
  ∑ b, weight u b * ∑ t, incidence (tapList (gateAt L (address _ b)) d) t *
    column B (laneWeight s) r t

theorem transpose_eval (L : Fin live → Gate width) (B : Predecessor k width) (s : E)
    (r : Fin k → E) (u : Fin (Nat.clog 2 live) → E) (β : E) :
    batch (actual L B s r u) β = scalar B (laneWeight s) r (newWeights L u β) := by
  simp only [scalar, newWeights, batch, Sumcheck.powers_eval, actual, transpose, sum_mul, mul_sum]
  conv_lhs => arg 2; ext d; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro b _
  ac_rfl

/-- Keeping an address outside the finite predecessor table reads the netlist's zero padding. -/
def readRow (v : Fin width → Bool) (j : ℕ) := if hj : j < width then v ⟨j,hj⟩ else false

structure Claim (E : Type*) (k n : ℕ) where
  value : E
  point : Fin k → E
  mu : Lane → E
  weights : Fin n → E

def Claim.trueValue {n : Nat} (c : Claim E k n) (B : Predecessor k n) := scalar B c.mu c.point c.weights


end
end MldsaGkr.Reduction.GadgetLayer
