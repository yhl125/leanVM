module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring

/-! Adapted from the leanVM Keccak linear layer and reverse multiplication-friendly embedding.
The polynomial identities hold over any field, with characteristic two for the XOR steps.
The kernel checks the embedding and projection literals on every unit-vector triple. -/
@[expose] public section

namespace MldsaGkr.Reduction.FixedProjection

open Finset Polynomial

/-- `RMFE_EMBED` (`keccak.rs`), in decimal. -/
def embedLit : List ℕ := [4244747, 8354290, 4935178, 7500812, 5461978, 1907870, 310894, 7885382,
  621788, 1089150, 2036820, 2178300, 5045448, 7821168, 1602438, 8489494]

/-- `RMFE_PROJECT` (`keccak.rs`), in decimal. -/
def projectLit : List ℕ := [1, 140737488355327, 43218598786281, 32136906789799, 111925089164473,
  101951566367639, 112771593653537, 102871349771039, 126754541004432, 60819261648545,
  20682647020959, 30409630824272, 11891857888673, 6939470531743, 76314673122000, 70368744177664]

/-- The low `k` bits of `n`, as a list. -/
def bitsFrom : ℕ → ℕ → List Bool
  | _, 0 => []
  | n, k + 1 => decide (n % 2 = 1) :: bitsFrom (n / 2) k

/-- The sum of two binary polynomials. -/
def xorL : List Bool → List Bool → List Bool
  | [], l => l
  | x :: xs, [] => x :: xs
  | x :: xs, y :: ys => (x ^^ y) :: xorL xs ys

/-- The product of two binary polynomials. -/
def mulGF2 : List Bool → List Bool → List Bool
  | [], _ => []
  | a :: A, B => xorL (if a then B else []) (false :: mulGF2 A B)

/-- The parity of the coefficients of `M` that `mask` selects, among the first `47`. -/
def parityL (mask : ℕ) (M : List Bool) : Bool :=
  (List.range 47).foldl (fun acc c ↦ acc ^^ (mask.testBit c && M.getD c false)) false

/-- The embedding lemma on unit vectors, as a boolean. -/
def rmfeOk (emb proj : List ℕ) : Bool :=
  (List.range 16).all fun a ↦ (List.range 16).all fun b ↦ (List.range 16).all fun i ↦
    parityL (proj.getD i 0) (mulGF2 (bitsFrom (emb.getD a 0) 24) (bitsFrom (emb.getD b 0) 24)) ==
      (i == a && a == b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
/-- Unit-vector identity on all 4096 triples, checked by the kernel. -/
theorem rmfeOk_lit : rmfeOk embedLit projectLit = true := by decide +kernel

theorem rmfeOk_at {a b i : ℕ} (ha : a < 16) (hb : b < 16) (hi : i < 16) :
    parityL (projectLit.getD i 0)
      (mulGF2 (bitsFrom (embedLit.getD a 0) 24) (bitsFrom (embedLit.getD b 0) 24)) =
        (i == a && a == b) := by
  have h := rmfeOk_lit
  simp only [rmfeOk, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h a ha b hb i hi

variable {E : Type*} [Field E]

def bitE (b : Bool) : E := if b then 1 else 0

@[simp] theorem bitE_true : bitE true = (1 : E) := rfl
@[simp] theorem bitE_false : bitE false = (0 : E) := rfl

theorem bitE_xor [CharP E 2] (a b : Bool) : bitE (a ^^ b) = (bitE a : E) + bitE b := by
  cases a <;> cases b <;> simp [bitE, CharTwo.add_self_eq_zero]

theorem bitE_and (a b : Bool) : bitE (a && b) = (bitE a : E) * bitE b := by
  cases a <;> cases b <;> simp [bitE]

/-- A binary polynomial, coefficient list lowest first, over `E`. -/
noncomputable def polyOfBits : List Bool → E[X]
  | [] => 0
  | b :: l => C (bitE b) + X * polyOfBits l

theorem coeff_polyOfBits : ∀ (l : List Bool) (c : ℕ),
    (polyOfBits (E := E) l).coeff c = bitE (l.getD c false)
  | [], c => by simp [polyOfBits]
  | b :: l, 0 => by simp [polyOfBits]
  | b :: l, c + 1 => by simp [polyOfBits, coeff_polyOfBits l c]

theorem polyOfBits_xorL [CharP E 2] : ∀ A B : List Bool, polyOfBits (xorL A B) = (polyOfBits A : E[X]) + polyOfBits B
  | [], l => by simp [xorL, polyOfBits]
  | x :: xs, [] => by simp [xorL, polyOfBits]
  | x :: xs, y :: ys => by
    simp only [xorL, polyOfBits, polyOfBits_xorL xs ys, bitE_xor, C_add]
    ring

theorem polyOfBits_mulGF2 [CharP E 2] : ∀ A B : List Bool,
    polyOfBits (mulGF2 A B) = (polyOfBits A : E[X]) * polyOfBits B
  | [], B => by simp [mulGF2, polyOfBits]
  | a :: A, B => by
    rw [mulGF2, polyOfBits_xorL]
    cases a <;> simp [polyOfBits, polyOfBits_mulGF2 A B] <;> ring

theorem bitsFrom_getD : ∀ (n k c : ℕ), (bitsFrom n k).getD c false = (decide (c < k) && n.testBit c)
  | n, 0, c => by simp [bitsFrom]
  | n, k + 1, 0 => by simp [bitsFrom, Nat.testBit_zero]
  | n, k + 1, c + 1 => by
    rw [bitsFrom, List.getD_cons_succ, bitsFrom_getD (n / 2) k c, Nat.testBit_div_two]
    simp

/-! ## The embedding and the projection over `E` -/

/-- `emb_a`, the embedding of the unit vector `a`, a polynomial of degree at most `23`. -/
noncomputable def embP (a : ℕ) : E[X] := polyOfBits (bitsFrom (embedLit.getD a 0) 24)

theorem embP_coeff (a c : ℕ) :
    (embP (E := E) a).coeff c = if c < 24 then bitE ((embedLit.getD a 0).testBit c) else 0 := by
  rw [embP, coeff_polyOfBits, bitsFrom_getD]
  by_cases h : c < 24 <;> simp [h]

theorem embP_natDegree (a : ℕ) : (embP (E := E) a).natDegree ≤ 23 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro c hc
  simp [embP_coeff, show ¬ c < 24 by lia]

/-- The projection to bit `mask`: the sum of the masked coefficients among the first `47`. -/
noncomputable def projE (mask : ℕ) (P : E[X]) : E :=
  ∑ c ∈ range 47, if mask.testBit c then P.coeff c else 0

theorem projE_add (mask : ℕ) (P Q : E[X]) : projE mask (P + Q) = projE mask P + projE mask Q := by
  simp only [projE, coeff_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

theorem projE_C_mul (mask : ℕ) (a : E) (P : E[X]) : projE mask (C a * P) = a * projE mask P := by
  simp only [projE, coeff_C_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  split_ifs <;> simp

theorem projE_sum {ι : Type} (mask : ℕ) (s : Finset ι) (P : ι → E[X]) :
    projE mask (∑ i ∈ s, P i) = ∑ i ∈ s, projE mask (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [projE]
  | insert a s ha ih => rw [Finset.sum_insert ha, projE_add, ih, Finset.sum_insert ha]

theorem sum_bitE_xor [CharP E 2] (f : ℕ → Bool) (n : ℕ) :
    ∑ c ∈ range n, (bitE (f c) : E) = bitE ((List.range n).foldl (fun acc c ↦ acc ^^ f c) false) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, List.range_succ, List.foldl_concat, bitE_xor]

/-- **The embedding lemma over `E`**: the projection to bit `i` of `emb_a · emb_b` is
`[i = a = b]`. -/
theorem projE_embP_mul [CharP E 2] {i a b : ℕ} (hi : i < 16) (ha : a < 16) (hb : b < 16) :
    projE (projectLit.getD i 0) (embP (E := E) a * embP b) = if i = a ∧ a = b then 1 else 0 := by
  rw [embP, embP, ← polyOfBits_mulGF2]
  unfold projE
  simp_rw [coeff_polyOfBits]
  have h : ∀ c, (if (projectLit.getD i 0).testBit c then
      bitE (E := E) ((mulGF2 (bitsFrom (embedLit.getD a 0) 24) (bitsFrom (embedLit.getD b 0) 24)).getD
        c false) else 0) =
      bitE ((projectLit.getD i 0).testBit c &&
        (mulGF2 (bitsFrom (embedLit.getD a 0) 24) (bitsFrom (embedLit.getD b 0) 24)).getD
          c false) := by
    intro c
    cases (projectLit.getD i 0).testBit c <;> simp
  simp_rw [h]
  rw [sum_bitE_xor]
  have := rmfeOk_at ha hb hi
  unfold parityL at this
  rw [this]
  by_cases h2 : a = b
  · subst h2
    by_cases h1 : i = a
    · subst h1; simp
    · have h3 : (i == a) = false := by simpa using h1
      simp [h3, h1]
  · have : (a == b) = false := by simpa using h2
    simp [this, h2]

/-- One lane's projection of the two embedded operands. -/
noncomputable def embed (u : Fin 16 → E) : E[X] := ∑ i, C (u i) * embP i

theorem project_product [CharP E 2] (i : Fin 16) (u v : Fin 16 → E) :
    projE (projectLit.getD i 0) (embed u * embed v) = u i * v i := by
  unfold embed
  rw [Finset.sum_mul_sum, projE_sum]
  simp_rw [projE_sum]
  have entry (a b : Fin 16) :
      projE (projectLit.getD i 0) (C (u a) * embP a * (C (v b) * embP b)) =
        if i = a ∧ a = b then u a * v b else 0 := by
    rw [show C (u a) * embP a * (C (v b) * embP b) =
          C (u a * v b) * (embP a * embP b) by rw [C_mul]; ring,
        projE_C_mul, projE_embP_mul i.isLt a.isLt b.isLt]
    simp [Fin.val_inj, mul_ite]
  simp_rw [entry, ite_and]
  simp

end MldsaGkr.Reduction.FixedProjection
