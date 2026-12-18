module

public import MldsaGkr.Reduction.FixedProjection.Rmfe
public import Mathlib.Data.Nat.Log
import all MldsaGkr.Reduction.ProductTreeStep.Round
public import Mathlib.Algebra.BigOperators.Fin

public section

namespace MldsaGkr.Reduction.FixedProjection

open Finset Polynomial
noncomputable section

abbrev Lane := Fin 16
abbrev Pack (k : ℕ) := Fin (2^k)
abbrev Predecessor (k width : ℕ) := Pack k → Lane → Fin width → Bool

structure Gate (width : ℕ) where
  z : List (Fin width)
  x : List (Fin width)
  y : List (Fin width)

variable {E : Type*} [Field E] {k width live : ℕ}

/-- The high instance coordinates in the native LSB-first pack order. -/
def packEq (r : Fin k → E) (v : Pack k) : E :=
  ∏ i : Fin k, if v.val.testBit i then r i else 1 - r i

def taps (ts : List (Fin width)) (B : Predecessor k width) (v : Pack k) (i : Lane) : Bool :=
  ts.foldr (fun t b => B v i t ^^ b) false

def output (g : Gate width) (B : Predecessor k width) (v : Pack k) (i : Lane) : Bool :=
  taps g.z B v i ^^ (taps g.x B v i && taps g.y B v i)

def operand (ts : List (Fin width)) (B : Predecessor k width) (v : Pack k) : Lane → E :=
  fun i => bitE (taps ts B v i)

def gatePoly (g : Gate width) (B : Predecessor k width) (v : Pack k) : E[X] :=
  embed (fun _ => 1) * embed (operand g.z B v) + embed (operand g.x B v) * embed (operand g.y B v)

theorem gate_projection [CharP E 2] (g : Gate width) (B : Predecessor k width) (v : Pack k)
    (i : Lane) : projE (projectLit.getD i 0) (gatePoly (E := E) g B v) = bitE (output g B v i) := by
  simp only [gatePoly, projE_add, project_product, one_mul, operand, output, bitE_xor, bitE_and]

theorem embed_degree (u : Lane → E) : (embed u).natDegree ≤ 23 :=
  natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans (embP_natDegree i)

theorem gate_degree (g : Gate width) (B : Predecessor k width) (v : Pack k) :
    (gatePoly (E := E) g B v).natDegree ≤ 46 :=
  natDegree_add_le_of_degree_le (natDegree_mul_le_of_le (embed_degree _) (embed_degree _))
    (natDegree_mul_le_of_le (embed_degree _) (embed_degree _))

abbrev Position (live : ℕ) := Fin (2 ^ Nat.clog 2 live)

/-- Padded positions have three empty tap lists and position weight zero. -/
def gateAt (L : Fin live → Gate width) (j : Position live) : Gate width :=
  if h : j.val < live then L ⟨j.val, h⟩ else ⟨[], [], []⟩

def weightAt (a : Fin live → E) (j : Position live) : E :=
  if h : j.val < live then a ⟨j.val, h⟩ else 0

variable (L : Fin live → Gate width) (B : Predecessor k width)
  (r : Fin k → E) (a : Fin live → E)

def honest : E[X] :=
  ∑ v, ∑ j : Position live, C (packEq r v * weightAt a j) * gatePoly (gateAt L j) B v

def incoming (mu : Lane → E) : E :=
  ∑ i, mu i * ∑ v, ∑ j, (packEq r v * a j) * bitE (output (L j) B v i)

private theorem sum_live (v : Pack k) (i : Lane) :
    (∑ j : Position live, (packEq r v * weightAt a j) * bitE (output (gateAt L j) B v i)) =
      ∑ j, (packEq r v * a j) * bitE (output (L j) B v i) := by
  let h := Nat.le_pow_clog (b := 2) (by decide) live
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have out : ¬ j.val < live := fun inside => hj ⟨⟨j.val, inside⟩, rfl⟩
    simp [weightAt, out]
  · intro j
    simp [gateAt, weightAt, Fin.castLE, j.isLt]

def projection (mu : Lane → E) (p : E[X]) : E :=
  ∑ i, mu i * projE (projectLit.getD i 0) p

theorem honest_projection [CharP E 2] (mu : Lane → E) :
    projection mu (honest L B r a) = incoming L B r a mu := by
  simp only [projection, honest, projE_sum, projE_C_mul, gate_projection, incoming, sum_live]

theorem honest_degree : (honest L B r a).natDegree ≤ 46 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_sum_le_of_forall_le _ _ fun _ _ =>
      (natDegree_C_mul_le _ _).trans (gate_degree _ _ _)

def laneWeight (s : E) (i : Lane) : E := (embP i).eval s

theorem laneWeight_eq (s : E) (i : Lane) : laneWeight s i =
    ∑ c ∈ range 24, if (embedLit.getD i 0).testBit c then s ^ c else 0 := by
  unfold laneWeight
  rw [eval_eq_sum_range' (n := 24) (by have := embP_natDegree (E := E) i; lia)]
  apply sum_congr rfl
  intro c hc
  rw [embP_coeff, ite_eq_left (mem_range.mp hc)]
  cases (embedLit.getD i 0).testBit c <;> simp

def atPoint (s : E) (u : Lane → E) : E := ∑ i, u i * laneWeight s i

/-- Boolean pack/position sum handed to the first normalized pack round. -/
theorem honest_eval (s : E) : (honest L B r a).eval s =
    ∑ v, ∑ j : Position live, let g := gateAt L j
      (packEq r v * weightAt a j) *
        ((∑ i, laneWeight s i) * atPoint s (operand g.z B v) +
          atPoint s (operand g.x B v) * atPoint s (operand g.y B v)) := by
  simp [honest, gatePoly, embed, eval_finsetSum, atPoint, laneWeight]

/-- The wire index is the exponent, starting at zero. -/
def message (m : Fin 47 → E) : E[X] := ∑ c, C (m c) * X ^ c.val

theorem message_coeff (m : Fin 47 → E) (c : Fin 47) : (message m).coeff c = m c := by
  simp [message, coeff_X_pow, Fin.val_inj]

theorem message_degree (m : Fin 47 → E) : (message m).natDegree ≤ 46 := by
  apply natDegree_sum_le_of_forall_le
  intro c _
  exact (natDegree_C_mul_le ..).trans (by rw [natDegree_X_pow]; lia)

/-- The wire-order mask sum performed before the grind and the draw. -/
def wireProjection (mu : Lane → E) (m : Fin 47 → E) : E :=
  ∑ c : Fin 47, (∑ i : Lane, if (projectLit.getD i 0).testBit c then mu i else 0) * m c

theorem wire_projection_eq (mu : Lane → E) (m : Fin 47 → E) :
    wireProjection mu m = projection mu (message m) := by
  unfold wireProjection projection projE
  simp_rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum, message_coeff]
  rw [Finset.sum_comm]
  simp [ite_mul, mul_ite]

theorem bad_embedding_points_le [CharP E 2] [Fintype E] [DecidableEq E]
    (mu : Lane → E) (m : Fin 47 → E) (c : E)
    (passes : wireProjection mu m = c) (wrong : c ≠ incoming L B r a mu) :
    (univ.filter (fun s : E => (message m).eval s = (honest L B r a).eval s)).card ≤ 46 := by
  apply ProductTreeStep.agreeing_le _ (message_degree m) (honest_degree L B r a)
  intro eq
  apply wrong
  rw [← passes, wire_projection_eq, eq, honest_projection]

end
end MldsaGkr.Reduction.FixedProjection
