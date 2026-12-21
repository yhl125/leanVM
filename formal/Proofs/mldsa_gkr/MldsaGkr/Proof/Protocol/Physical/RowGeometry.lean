import MldsaGkr.Proof.Protocol.Physical.RowProgram

namespace MldsaGkr.Proof.Protocol.Physical.Row
open MldsaGkr.Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable tables)
open MldsaGkr.Verifier.Sets (params publicBit sources rho tableData)
open MldsaGkr.Bridge.Sets (Stack position)
open MldsaGkr.Reduction.TerminalDraw (Bits address)
open MldsaGkr.Reduction.Sumcheck MldsaGkr.Reduction.FixedProjection
open MldsaGkr.Reduction.RowConstraints (Wire Form Item Inputs Tap degree_product_coordinate
  degree_sum degree_interpolate_one degree_X_le roundDegree)
open Finset MvPolynomial
noncomputable section
open scoped Classical
set_option maxRecDepth 65536

variable (v : Variant)

abbrev dim (p : ℕ) := (layout v).rowLog+p
abbrev Poly (E : Type*) [CommSemiring E] (p : ℕ) := MvPolynomial (Fin (dim v p)) E

theorem rho_le (t : ConstraintTable) : rho v t ≤ (layout v).rowLog := by cases v <;> cases t <;> decide

def posIndex {p} (b : Bits (dim v p)) := address p (fun i => b (i.natAdd (layout v).rowLog))
def low {p} (t : ConstraintTable) (i : Fin (rho v t)) : Fin (dim v p) :=
  ⟨i.val, by have := rho_le v t; have := i.isLt; unfold dim; lia⟩
def localRow {p} (t : ConstraintTable) (b : Bits (dim v p)) := (address (rho v t) (b ∘ low v t)).val

def active {p} (t : ConstraintTable) (i : Fin (dim v p)) : Prop := i.val < rho v t ∨ (layout v).rowLog ≤ i.val

/-- Each omitted row coordinate is a pad factor instead of an equality factor. -/
def selector {R : Type*} [CommRing R] {p} (t : ConstraintTable) (a x : Fin (dim v p) → R) : R :=
  ∏ i, if active v t i then 1 + a i + x i else x i

/-- Coordinates of the unique Boolean point selected by a Boolean τ. -/
def lifted {p} (t : ConstraintTable) (b : Bits (dim v p)) : Bits (dim v p) :=
  fun i => if active v t i then b i else true

variable {E : Type*} [Field E] {p : ℕ}

theorem selector_vertex [CharP E 2] (t : ConstraintTable) (a b : Bits (dim v p)) :
    selector v t (vertex (F := E) a) (vertex b) = if b = lifted v t a then 1 else 0 := by
  have h (i : Fin (dim v p)) :
      (if active v t i then 1 + vertex (F := E) a i + vertex b i else vertex b i) =
        if b i = lifted v t a i then 1 else 0 := by
    by_cases e : active v t i
    all_goals simp only [e, lifted, vertex, ite_true, ite_false]
    cases a i <;> cases b i <;> simp [CharTwo.add_self_eq_zero]
  simp only [selector, h, Fintype.prod_boole, ← funext_iff]

theorem covers (t : ConstraintTable) (r : ℕ) (hr : r < 2^rho v t) (i : Fin (2^p)) :
    ∃ b : Bits (dim v p), localRow v t (lifted v t b) = r ∧ posIndex v (lifted v t b) = i := by
  let x : Fin (2^rho v t) := ⟨r, hr⟩
  let b : Bits (dim v p) := Fin.append
    (fun j => if h : j.val < rho v t then (address _).symm x ⟨j,h⟩ else true)
    ((address _).symm i)
  refine ⟨b, ?_, ?_⟩
  · have h : lifted v t b ∘ low v t = (address _).symm x := by
      funext j
      have l : (low v (p := p) t j).val < rho v t := j.isLt
      simp only [Function.comp_apply, lifted, active, l, true_or, ite_true]
      let k : Fin (layout v).rowLog := ⟨j.val, j.isLt.trans_le (rho_le v t)⟩
      change b (k.castAdd p) = _
      dsimp only [b]
      rw [Fin.append_left]
      simp [k, j.isLt]
    simp [localRow, h, x]
  · unfold posIndex
    rw [← (address p).apply_symm_apply i]
    congr 1
    funext j
    have hi : active v t (j.natAdd (layout v).rowLog) := Or.inr (by change (layout v).rowLog ≤ (layout v).rowLog + j.val; lia)
    simp only [lifted, hi, ite_true, b, Fin.append_right]

theorem degree_selector (i : Fin (dim v p)) (t : ConstraintTable) (a : Fin (dim v p) → E) :
    (selector v t (fun j => C (a j)) X).degreeOf i ≤ 1 := by
  apply degree_product_coordinate
  intro j
  by_cases h : active v t j
  · simp only [h, ite_true]
    apply (degreeOf_add_le ..).trans
    exact max_le ((degreeOf_add_le ..).trans (by simp)) (degree_X_le i j)
  · simpa [h] using degree_X_le (E := E) i j

theorem total_selector_tau (t : ConstraintTable) (b : Bits (dim v p)) :
    (selector v t X (fun i => C (vertex (F := E) b i))).totalDegree ≤ dim v p := by
  apply (totalDegree_finsetProd ..).trans
  calc
    _ ≤ ∑ _ : Fin (dim v p), 1 := by
      apply sum_le_sum
      intro i _
      split_ifs
      · apply (totalDegree_add ..).trans
        apply max_le _ (by simp)
        exact (totalDegree_add ..).trans (by simp)
      · simp
    _ = _ := by simp

end
end MldsaGkr.Proof.Protocol.Physical.Row
