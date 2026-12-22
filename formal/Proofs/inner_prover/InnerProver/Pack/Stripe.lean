import InnerProver.Pack.Store

namespace MldsaGkr.Prover.Pack
open Inputs Values Bridge Bridge.ConstraintWiring MldsaGkr.Rows
structure Stripe (a b : Words) (base height count start stop : Nat) (merge : Bool)
    (val : Nat → Nat → Bool) : Prop extends Change a b base (base+height*count) where
  read : ∀ c < count, ∀ r < height, let k := base+height*c+r
    atBit b k = if start ≤ r ∧ r < stop then combine merge (atBit a k) (val c r) else atBit a k

variable {base height count : Nat} {merge : Bool} {val : Nat → Nat → Bool}

theorem in_stripe {c r : Nat} (hc : c < count) (hr : r < height) :
    base+height*c+r < base+height*count := by
  have lt := Nat.mul_le_mul_left height hc
  rw [Nat.mul_succ] at lt
  omega

theorem stripe_cols (a : Words) (f : Words → Nat → Words) (lo first len : Nat)
    (fit : base+height*count ≤ 64*a.size) (hr : first+len ≤ height)
    (cell : ∀ c < count, ∀ w : Words, w.size = a.size →
      Segment w (f w (lo+c)) (base+height*c+first) len merge (fun j => val c (first+j))) :
    Stripe a ((List.range' lo count).foldl f a) base height count first (first+len) merge val := by
  let P (c : Nat) (w : Words) := Stripe a w base height c first (first+len) merge val
  apply loop (n:=count) lo a P
  · exact ⟨⟨rfl,fun _ _ _ => rfl⟩,fun _ hc => (Nat.not_lt_zero _ hc).elim⟩
  intro c w prev
  have size := prev.size
  have h := cell _ c.isLt w size
  have endBound := Nat.mul_le_mul_left height c.isLt
  rw [Nat.mul_succ] at endBound
  refine ⟨⟨h.size.trans size,?_⟩,?_⟩
  · intro k hk hu
    rw [Nat.mul_succ] at hu
    exact (h.keep k (by omega) (by omega)).trans (prev.keep k hk (by omega))
  intro b hb r hrow
  dsimp only
  by_cases eq : b = c.val
  · subst b
    have e := prev.keep (base+height*c.val+r) (by omega) (.inr (by omega))
    split
    · next inside =>
      have s := h.read (r-first) (by omega)
      rw [show base+height*c.val+first+(r-first) = base+height*c.val+r by omega,
        show first+(r-first) = r by omega,e] at s
      exact s
    · exact (h.keep _ (by omega) (by omega)).trans e
  · have l : b < c.val := by omega
    have bound := in_stripe (base:=base) l hrow
    exact (h.keep _ (by omega) (.inl (by omega))).trans (prev.read _ l _ hrow)

theorem stripe_init (a : Words) : Stripe a a base height count 0 0 merge val :=
  ⟨⟨rfl,fun _ _ _ => rfl⟩,fun _ _ _ h => (ite_eq_right (by omega)).symm⟩

theorem Stripe.join {a b c : Words} {k z : Nat}
    (x : Stripe a b base height count 0 k merge val)
    (y : Stripe b c base height count k z merge val) (hz : k ≤ z) :
    Stripe a c base height count 0 z merge val := by
  refine ⟨⟨y.size.trans x.size,fun i hi hu =>
    (y.keep i (by rw [x.size];exact hi) hu).trans (x.keep i hi hu)⟩,?_⟩
  intro i hi r hr
  have e := x.read _ hi _ hr
  have d := y.read _ hi _ hr
  dsimp only at e d ⊢
  rw [d,e]
  split_ifs <;> first | rfl | omega

theorem Stripe.get {a b : Words} (x : Stripe a b base height count 0 height merge val)
    {c r : Nat} (hc : c < count) (hr : r < height) :
    atBit b (base+height*c+r) =
      combine merge (atBit a (base+height*c+r)) (val c r) := by
  exact (x.read c hc r hr).trans (ite_eq_left ⟨Nat.zero_le _,hr⟩)

end MldsaGkr.Prover.Pack
