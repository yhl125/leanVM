import MldsaGkr.Proof.Protocol.RowTarget
import MldsaGkr.Reduction.RowConstraints.Polynomial
namespace MldsaGkr.Proof.Protocol

variable {B : Type*}

variable {A : Type*}
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 20000

def rowSeries (α : E) (f : A → E) : Nat → List A → E
  | _,[] => 0
  | k,u::us => α^k * f u + rowSeries α f (k+1) us

theorem series_append (α : E) (f : A → E) (k : Nat) (xs ys : List A) :
    rowSeries α f k (xs++ys) = rowSeries α f k xs + rowSeries α f (k+xs.length) ys := by
  induction xs generalizing k with
  | nil => simp [rowSeries]
  | cons x xs ih => simp only [List.cons_append,rowSeries,ih,List.length_cons,add_assoc,
      Nat.add_comm 1 xs.length]

theorem series_map (α : E) (f : B → E) (g : A → B) (k : Nat) (xs : List A) :
    rowSeries α f k (xs.map g) = rowSeries α (fun x => f (g x)) k xs := by
  induction xs generalizing k <;> simp_all [rowSeries]

theorem series_mul (α s : E) (f : A → E) (k : Nat) (xs : List A) :
    rowSeries α (fun x => s*f x) k xs = s * rowSeries α f k xs := by
  induction xs generalizing k with
  | nil => simp [rowSeries]
  | cons x xs ih => simp only [rowSeries,ih,mul_add]; ring

theorem powers_dot (α : E) (f : A → E) (k : Nat) (xs : List A) (hb : k+xs.length ≤ 457) :
    dot ((powers α 457).drop k) (xs.map f) = rowSeries α f k xs := by
  induction xs generalizing k with
  | nil => simp [rowSeries,dot]
  | cons x xs ih =>
    have lim : k < 457 := by simp only [List.length_cons] at hb; lia
    have h : k < (powers α 457).length := by rwa [LeanVM.Protocol.Whir.Sound.length_powers]
    rw [List.drop_eq_getElem_cons h,List.map_cons,LeanVM.Protocol.Whir.Complete.dot_cons,
      ←List.getD_eq_getElem _ 0 h,powers_getD α lim,ih _ (by simp only [List.length_cons] at hb; lia)]
    rfl

private theorem series_fin (α : E) (f : A → E) (k : Nat) (xs : List A) :
    rowSeries α f k xs = ∑ j : Fin xs.length, α^(k+j.val) * f xs[j] := by
  induction xs generalizing k with
  | nil => simp [rowSeries]
  | cons x xs ih =>
    simp only [rowSeries,List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Nat.add_zero,Fin.getElem_fin,List.getElem_cons_zero,
      Fin.val_succ,List.getElem_cons_succ,ih]
    apply congrArg (α^k * f x + ·)
    apply sum_congr rfl
    intro j _
    rw [show k+1+j.val = k+(j.val+1) by lia]

attribute [local irreducible] items

theorem terminal_series {p} (pr : Prior E p) (τ : Fin (dim p) → E) (α : E)
    (x : Fin (dim p) → E) (u : Inputs E) :
    terminal (RingHom.id E) pr τ α x u =
      rowSeries α (fun z : Item => selector z.table (pointFor pr τ z) x * body (basisImage pr) u z) 0 items := by
  rw [series_fin,terminal]
  simp only [RingHom.id_apply,Nat.zero_add]
  let e : Fin (batchDegree+1) ≃ Fin items.length :=
    finCongr (by rw [item_count,batch_degree_value])
  rw [←e.sum_comp]
  apply sum_congr rfl
  intro j _
  change α^j.val * selector (item j).table (pointFor pr τ (item j)) x * body _ u (item j) =
    α^j.val * (selector (item j).table (pointFor pr τ (item j)) x * body _ u (item j))
  exact mul_assoc _ _ _

end
end MldsaGkr.Proof.Protocol

