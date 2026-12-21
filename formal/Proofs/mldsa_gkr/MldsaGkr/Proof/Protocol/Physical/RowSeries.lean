import MldsaGkr.Proof.Protocol.Physical.RowTarget
import MldsaGkr.Proof.Protocol.RowSeries

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open Row
open Reduction.RowConstraints (Item Inputs)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 20000
variable {A : Type*}

theorem powers_dot {n : Nat} (α : E) (f : A → E) (k : Nat) (xs : List A) (hb : k+xs.length ≤ n) :
    dot ((powers α n).drop k) (xs.map f) = rowSeries α f k xs := by
  induction xs generalizing k with
  | nil => simp [rowSeries,dot]
  | cons x xs ih =>
    have lim : k < n := by simp only [List.length_cons] at hb; lia
    have h : k < (powers α n).length := by rwa [LeanVM.Protocol.Whir.Sound.length_powers]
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

private theorem series_list {n : Nat} (xs : List A) (len : xs.length = n)
    (y : Fin n → A) (hy : ∀ i, y i = xs[i.val]'(i.isLt.trans_eq len.symm))
    (α : E) (f g : A → E) :
    (∑ j : Fin n, α^j.val * f (y j) * g (y j)) = rowSeries α (fun z => f z * g z) 0 xs := by
  subst n
  simp only [series_fin,Nat.zero_add,Fin.getElem_fin,mul_assoc,hy]

theorem terminal_series (v : Variant) {p} (pr : Prior v E p) (τ : Fin (dim v p) → E) (α : E)
    (x : Fin (dim v p) → E) (u : Inputs E) :
    terminal v (RingHom.id E) pr τ α x u =
      rowSeries α (fun z : Item => selector v z.table (pointFor v pr τ z) x *
        body v (basisImage v pr) u z) 0 (items v) := by
  simp only [terminal,RingHom.id_apply,Function.comp_def]
  exact series_list (items v) (item_count v) (item v) (fun _ => rfl) α
    (fun z : Item => selector v z.table (pointFor v pr τ z) x) (body v (basisImage v pr) u)

end
end MldsaGkr.Proof.Protocol.Physical
