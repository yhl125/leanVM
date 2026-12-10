import MldsaGkr.Reduction.Sumcheck
import MldsaGkr.Bridge.ConstraintWiring.Rows

namespace MldsaGkr.Reduction.RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Reduction.TerminalDraw MldsaGkr.Reduction.Sumcheck
open Finset MvPolynomial
noncomputable section
open scoped Classical

abbrev dim (p : ℕ) := 14+p
abbrev Poly (E : Type*) [CommSemiring E] (p : ℕ) := MvPolynomial (Fin (dim p)) E

def rho (t : Table) := Nat.log2 t.height

theorem height (t : Table) : 2^(rho t) = t.height := by cases t <;> decide
theorem rho_le (t : Table) : rho t ≤ 14 := by cases t <;> decide

def posIndex {p} (b : Bits (dim p)) := address p (fun i => b (i.natAdd 14))
def low {p} (t : Table) (i : Fin (rho t)) : Fin (dim p) :=
  ⟨i.val, by have := rho_le t; have := i.isLt; unfold dim; lia⟩
def localRow {p} (t : Table) (b : Bits (dim p)) := (address (rho t) (b ∘ low t)).val

def active {p} (t : Table) (i : Fin (dim p)) : Prop := i.val < rho t ∨ 14 ≤ i.val

/-- Each omitted row coordinate is a pad factor instead of an equality factor. -/
def selector {R : Type*} [CommRing R] {p} (t : Table) (a x : Fin (dim p) → R) : R :=
  ∏ i, if active t i then 1 + a i + x i else x i

/-- Coordinates of the unique Boolean point selected by a Boolean τ. -/
def lifted {p} (t : Table) (b : Bits (dim p)) : Bits (dim p) :=
  fun i => if active t i then b i else true

variable {E : Type*} [Field E] {p : ℕ}

theorem selector_vertex [CharP E 2] (t : Table) (a b : Bits (dim p)) :
    selector t (vertex (F := E) a) (vertex b) = if b = lifted t a then 1 else 0 := by
  have h (i : Fin (dim p)) :
      (if active t i then 1 + vertex (F := E) a i + vertex b i else vertex b i) =
        if b i = lifted t a i then 1 else 0 := by
    by_cases e : active t i
    all_goals simp only [e, lifted, vertex, ite_true, ite_false]
    cases a i <;> cases b i <;> simp [CharTwo.add_self_eq_zero]
  simp only [selector, h, Fintype.prod_boole, ← funext_iff]

theorem covers (t : Table) (r : ℕ) (hr : r < t.height) (i : Fin (2^p)) :
    ∃ b : Bits (dim p), localRow t (lifted t b) = r ∧ posIndex (lifted t b) = i := by
  let x : Fin (2^rho t) := ⟨r, by rwa [height]⟩
  let b : Bits (dim p) := Fin.append
    (fun j => if h : j.val < rho t then (address _).symm x ⟨j,h⟩ else true)
    ((address _).symm i)
  refine ⟨b, ?_, ?_⟩
  · have h : lifted t b ∘ low t = (address _).symm x := by
      funext j
      have l : (low (p := p) t j).val < rho t := j.isLt
      simp only [Function.comp_apply, lifted, active, l, true_or, ite_true]
      let k : Fin 14 := ⟨j.val, j.isLt.trans_le (rho_le t)⟩
      change b (k.castAdd p) = _
      dsimp only [b]
      rw [Fin.append_left]
      simp [k, j.isLt]
    simp [localRow, h, x]
  · unfold posIndex
    rw [← (address p).apply_symm_apply i]
    congr 1
    funext j
    have hi : active t (j.natAdd 14) := Or.inr (by change 14 ≤ 14 + j.val; lia)
    simp only [lifted, hi, ite_true, b, Fin.append_right]

theorem degree_sum {σ I : Type*} (i : σ) (s : Finset I) (f : I → MvPolynomial σ E)
    (d : ℕ) (h : ∀ k ∈ s, (f k).degreeOf i ≤ d) : (∑ k ∈ s, f k).degreeOf i ≤ d :=
  (degreeOf_sum_le ..).trans (Finset.sup_le h)

theorem degree_product_coordinate {v} (i : Fin v) (f : Fin v → MvPolynomial (Fin v) E)
    (h : ∀ j, (f j).degreeOf i ≤ if j = i then 1 else 0) :
    (∏ j, f j).degreeOf i ≤ 1 := by
  apply (degreeOf_prod_le ..).trans
  simpa using sum_le_sum (s := univ) (fun j _ => h j)

theorem degree_X_le {v} (i j : Fin v) :
    (X j : MvPolynomial (Fin v) E).degreeOf i ≤ if j = i then 1 else 0 := by
  by_cases h : j = i
  · simp [h]
  · simp [h, degreeOf_X_of_ne (Ne.symm h)]

theorem degree_interpolate_one {v} (i : Fin v) (a : Bits v → E) :
    (interpolate id a).degreeOf i ≤ 1 := by
  apply degree_sum
  intro b _
  apply (degreeOf_C_mul_le ..).trans
  apply degree_product_coordinate
  intro j
  cases b j
  · exact (degreeOf_sub_le ..).trans (max_le (by simp) (degree_X_le i j))
  · exact degree_X_le i j

theorem degree_selector (i : Fin (dim p)) (t : Table) (a : Fin (dim p) → E) :
    (selector t (fun j => C (a j)) X).degreeOf i ≤ 1 := by
  apply degree_product_coordinate
  intro j
  by_cases h : active t j
  · simp only [h, ite_true]
    apply (degreeOf_add_le ..).trans
    exact max_le ((degreeOf_add_le ..).trans (by simp)) (degree_X_le i j)
  · simpa [h] using degree_X_le (E := E) i j

theorem total_selector_tau (t : Table) (b : Bits (dim p)) :
    (selector t X (fun i => C (vertex (F := E) b i))).totalDegree ≤ dim p := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ : Fin (dim p), 1 := by
      apply sum_le_sum
      intro i _
      split_ifs
      · apply (totalDegree_add ..).trans
        apply max_le _ (by simp)
        exact (totalDegree_add ..).trans (by simp)
      · simp
    _ = _ := by simp

end
end MldsaGkr.Reduction.RowConstraints
