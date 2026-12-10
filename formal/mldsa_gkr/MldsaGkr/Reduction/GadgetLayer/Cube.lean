import MldsaGkr.Reduction.GadgetLayer.Rounds

namespace MldsaGkr.Reduction.GadgetLayer
open Finset Polynomial TerminalDraw
open ProductTreeStep (blend received)
noncomputable section
variable {E V : Type*} [Field E] {n : ℕ}

/-- A coordinate supplies its endpoint weights, its wire decoder and its draw.
Both constructors put the current claim into the missing coefficient. -/
structure Coordinate (E : Type*) [Field E] where
  w : Bool → E
  wire : E → E[X]
  draw : E

structure Normal (E : Type*) where
  c₁ : E
  c₂ : E
  draw : E

structure Cubic (E : Type*) where
  c₀ : E
  c₂ : E
  c₃ : E
  draw : E

def Normal.coord [CharP E 2] (r : E) (m : Normal E) : Coordinate E :=
  ⟨fun b => if b then r else 1-r, fun c => received c r m.c₁ m.c₂, m.draw⟩

def Cubic.coord [CharP E 2] (m : Cubic E) : Coordinate E :=
  ⟨fun _ => 1, fun c => ordinary c m.c₀ m.c₂ m.c₃, m.draw⟩

def weighted (w : Fin n → Bool → E) (v : Bits n → E) :=
  ∑ b, (∏ i, w i (b i)) * v b

theorem weighted_cons (w : Fin (n+1) → Bool → E) (v : Bits (n+1) → E) :
    weighted w v = w 0 false * weighted (Fin.tail w) (fun b => v (Fin.cons false b)) +
      w 0 true * weighted (Fin.tail w) (fun b => v (Fin.cons true b)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  unfold weighted
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    mul_sum, Fin.tail_def, mul_assoc]
  ac_rfl

def bindTable (bind : E → V → V → V) (x : E) (v : Bits (n+1) → V) (b : Bits n) :=
  bind x (v (Fin.cons false b)) (v (Fin.cons true b))

def folded (bind : E → V → V → V) : {n : ℕ} → (Fin n → E) → (Bits n → V) → V
  | 0, _, v => v Fin.elim0
  | _+1, r, v => folded bind (Fin.tail r) (bindTable bind (r 0) v)

theorem folded_linear (bind : E → V → V → V) (f : V → E)
    (lin : ∀ x a b, f (bind x a b) = blend x (f a) (f b))
    (r : Fin n → E) (v : Bits n → V) :
    f (folded bind r v) = ∑ b, weight r b * f (v b) := by
  induction n with
  | zero => simp [folded, weight]; congr
  | succ n ih =>
    rw [folded, ih]
    change _ = weighted (fun i b => if b then r i else 1-r i) _
    rw [weighted_cons]
    simp only [bindTable, lin, blend, mul_add, sum_add_distrib, weighted, weight,
      mul_sum, Fin.tail_def, Bool.false_eq_true, ite_false, ite_true]
    congr 1 <;> apply sum_congr rfl <;> intro b _ <;> ring

def truth (K : V → E) (m : Fin n → Coordinate E) (v : Bits n → V) :=
  weighted (fun i => (m i).w) (K ∘ v)

end
end MldsaGkr.Reduction.GadgetLayer
