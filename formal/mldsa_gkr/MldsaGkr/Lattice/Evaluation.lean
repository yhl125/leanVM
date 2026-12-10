module

public import MldsaGkr.Lattice.Network
import Mathlib.Tactic.Ring

@[expose] public section
namespace MldsaGkr.Lattice
open MLDSA.Spec Finset

/-- Direct evaluation of an ML-DSA specification coefficient vector in ML-DSA specification frequency order. -/
def ev (a : Rq) : Rq := Vector.ofFn (evalAt a.get)

theorem ev_get (a : Rq) (f : Fin 256) : (ev a).get f = evalAt a.get f := by
  exact Vector.getElem_ofFn (f := evalAt a.get) f.isLt

theorem fold_sum (g : Nat → Zq) (n : Nat) :
    (List.range n).foldl (fun acc i => acc + g i) 0 = ∑ i ∈ range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, List.foldl_append, ih, sum_range_succ]

theorem root_neg (f : Fin 256) : root f ^ 256 = -1 := by revert f; decide +kernel

-- Coefficient i of the first factor contributes once to output t in ML-DSA specification's fold.
private def term (a b : Rq) (t : Fin 256) (i : Nat) : Zq :=
  if i ≤ t.val then a[i]! * b[t.val - i]! else -(a[i]! * b[n + t.val - i]!)

private theorem mul_coeff (a b : Rq) (t : Fin 256) :
    (rqMul a b).get t = ∑ i : Fin 256, term a b t i.val := by
  change (Vector.ofFn _)[t.val] = _
  rw [Vector.getElem_ofFn, Fin.sum_univ_eq_sum_range (term a b t), ← fold_sum]
  congr 1
  funext acc i
  by_cases hi : i ≤ t.val <;> simp [term, hi, sub_eq_add_neg]

private theorem weighted_term (a b : Rq) (f i j : Fin 256) :
    term a b (j + i) i.val * root f ^ (j + i).val =
      (a.get i * root f ^ i.val) * (b.get j * root f ^ j.val) := by
  have v := Fin.val_add j i
  have ai := getElem!_pos a i.val i.isLt
  have bj := getElem!_pos b j.val j.isLt
  by_cases fits : j.val + i.val < 256
  · have v' : (j+i).val = j.val + i.val := by lia
    simp only [term, v', Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, ai, bj, pow_add]
    change (a.get i * b.get j) * _ = _
    ring
  · have lt : (j+i).val < i.val := by lia
    have idx : n + (j+i).val - i.val = j.val := by unfold n; lia
    have carry : j.val + i.val = 256 + (j+i).val := by lia
    have powers : root f ^ j.val * root f ^ i.val = -(root f ^ (j+i).val) := by
      rw [← pow_add, carry, pow_add, root_neg, neg_one_mul]
    simp only [term, Nat.not_le.mpr lt, ↓reduceIte, idx, ai, bj]
    calc
      _ = a.get i * b.get j * (-(root f ^ (j+i).val)) := by
        change -(a.get i * b.get j) * _ = _
        ring
      _ = _ := by rw [← powers]; ring

/-- ML-DSA specification negacyclic multiplication evaluates to coordinatewise multiplication. -/
theorem ev_mul (a b : Rq) (f : Fin 256) :
    (ev (rqMul a b)).get f = (ev a).get f * (ev b).get f := by
  simp only [ev_get, evalAt, mul_coeff, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addRight i)
    (fun t : Fin 256 => term a b t i.val * root f ^ t.val)]
  exact sum_congr rfl (fun j _ => weighted_term a b f i j)

end MldsaGkr.Lattice
