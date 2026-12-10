module

public import MldsaGkr.Lattice.Evaluation
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum.Prime

@[expose] public section
namespace MldsaGkr.Lattice
open MLDSA.Spec Finset

private instance : Fact q.Prime := ⟨by norm_num [q]⟩

private theorem primitive : IsPrimitiveRoot (1753 : Zq) 512 := by
  apply IsPrimitiveRoot.mk_of_lt _ (by decide) (by decide +kernel)
  have check : ∀ i : Fin 512, 0 < i.val → (1753 : Zq) ^ i.val ≠ 1 := by decide +kernel
  exact fun i pos lt => check ⟨i, lt⟩ pos

private theorem root_injective : Function.Injective root := by
  have rev : ∀ i : Fin 256, BitRev8 i.val < 256 ∧ BitRev8 (BitRev8 i.val) = i.val := by
    decide +kernel
  intro f j eq
  have hf := (rev f).1
  have hj := (rev j).1
  have exps := primitive.pow_inj (i := 2 * BitRev8 f.val + 1)
    (j := 2 * BitRev8 j.val + 1) (by lia) (by lia) eq
  have bits : BitRev8 f.val = BitRev8 j.val := by lia
  exact Fin.ext ((rev f).2.symm.trans ((congrArg BitRev8 bits).trans (rev j).2))

private theorem root_ne_zero (f : Fin 256) : root f ≠ 0 :=
  pow_ne_zero _ (by decide : (1753 : Zq) ≠ 0)

-- Read ML-DSA specification's 512-entry inverse power vector at precisely its reconstruction index.
private theorem inverse_weight (j t : Fin 256) :
    inverseRootPowers[((2 * BitRev8 j.val + 1) * t.val) % 512]! = (root j)⁻¹ ^ t.val := by
  let e := (2 * BitRev8 j.val + 1) * t.val
  let k := e % 512
  have hk : k < 512 := Nat.mod_lt _ (by decide)
  have periodic (v : Nat) : (1753 : Zq) ^ (v % 512) = 1753 ^ v := by
    rw [primitive.eq_orderOf]
    exact pow_mod_orderOf _ _
  calc
    inverseRootPowers[k]! = (1753 : Zq) ^ (512 - k) := by
      rw [getElem!_pos inverseRootPowers k hk]
      simp only [inverseRootPowers, Vector.getElem_ofFn, periodic]
    _ = ((1753 : Zq) ^ k)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add, show 512 - k + k = 512 by lia]
      exact primitive.pow_eq_one
    _ = (root j)⁻¹ ^ t.val := by rw [periodic, inv_pow, root, ← pow_mul]

private theorem reconstructed_coeff (a : Rq) (t : Fin 256) :
    (coefficientsFromSamples a).get t =
      (8347681 : Zq) * ∑ j : Fin 256, a.get j * (root j)⁻¹ ^ t.val := by
  let weight (u : Fin n) (j : Nat) := a[j]! *
    inverseRootPowers[((2 * BitRev8 j + 1) * u.val) % 512]!
  let entry (u : Fin n) := (8347681 : Zq) *
    (List.range n).foldl (fun acc j => acc + weight u j) 0
  have take : (coefficientsFromSamples a).get t = entry t :=
    Vector.getElem_ofFn (f := entry) t.isLt
  rw [take]
  apply congrArg ((8347681 : Zq) * ·)
  rw [fold_sum, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  exact congrArg₂ (· * ·) (getElem!_pos a j.val j.isLt) (inverse_weight j t)

private theorem orthogonal (j f : Fin 256) :
    (8347681 : Zq) * (∑ t : Fin 256, ((root j)⁻¹ * root f) ^ t.val) =
      if j = f then 1 else 0 := by
  split_ifs with eq
  · subst j
    simp only [inv_mul_cancel₀ (root_ne_zero f), one_pow, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    decide +kernel
  · let x := (root j)⁻¹ * root f
    have hx : x ≠ 1 := by
      intro isOne
      apply eq (root_injective _)
      calc
        root j = root j * x := by rw [isOne, mul_one]
        _ = root f := by rw [show x = _ by rfl, ← mul_assoc, mul_inv_cancel₀ (root_ne_zero j), one_mul]
    have endPow : x ^ 256 = 1 := by simp [x, mul_pow, inv_pow, root_neg]
    have product := geom_sum_mul x 256
    rw [endPow, sub_self] at product
    have zero := (mul_eq_zero.mp product).resolve_right (sub_ne_zero.mpr hx)
    rw [Fin.sum_univ_eq_sum_range (fun i => x ^ i), zero, mul_zero]

private theorem ev_reconstruct (a : Rq) : ev (coefficientsFromSamples a) = a := by
  apply Vector.ext
  intro i hi
  let f : Fin 256 := ⟨i, hi⟩
  change (ev (coefficientsFromSamples a)).get f = a.get f
  simp only [ev_get, evalAt, reconstructed_coeff]
  calc
    _ = ∑ t : Fin 256, ∑ j : Fin 256,
          a.get j * (8347681 * ((root j)⁻¹ * root f) ^ t.val) := by
      apply sum_congr rfl
      intro t _
      rw [mul_sum, sum_mul]
      apply sum_congr rfl
      intro j _
      rw [mul_pow]
      ring
    _ = ∑ j : Fin 256, ∑ t : Fin 256,
          a.get j * (8347681 * ((root j)⁻¹ * root f) ^ t.val) := sum_comm
    _ = ∑ j : Fin 256, a.get j * (if j = f then 1 else 0) := by
      apply sum_congr rfl
      intro j _
      rw [← orthogonal]
      simp only [mul_sum]
    _ = a.get f := by
      simp only [mul_ite, mul_one, mul_zero]
      exact sum_ite_eq_of_mem' univ f (fun j : Fin 256 => a.get j) (mem_univ f)

/-- Both compositions with ML-DSA specification's coefficient reconstruction are the identity. -/
theorem ev_inverse (a : Rq) :
    ev (coefficientsFromSamples a) = a ∧ coefficientsFromSamples (ev a) = a := by
  let : Finite Rq := Finite.of_injective (fun v : Rq => v.get) (by
    intro v w eq
    exact Vector.ext fun i hi => congrFun eq ⟨i, hi⟩)
  have surj : Function.Surjective ev := fun v => ⟨_, ev_reconstruct v⟩
  exact ⟨ev_reconstruct a, Finite.injective_iff_surjective.mpr surj (ev_reconstruct (ev a))⟩

end MldsaGkr.Lattice
