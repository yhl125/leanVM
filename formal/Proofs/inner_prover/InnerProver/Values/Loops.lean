import InnerProver.Inputs.All

namespace MldsaGkr.Prover.Values

variable {α : Type} [Inhabited α] {n : Nat}

-- Keep the dependent index in the source while the generator grows a plain array by push.
def tab (f : Fin n → α) (len : Nat := n) := Array.ofFn (n := len) fun i =>
  if h : i.val < n then f ⟨i.val,h⟩ else default

@[simp] theorem size_tab (f : Fin n → α) (l : Nat) : (tab f l).size = l := Array.size_ofFn

theorem tab_read (f : Fin n → α) {l i : Nat} (hi : i < n) (hl : i < l) :
    (tab f l)[i]! = f ⟨i,hi⟩ := by
  rw [getElem!_pos _ _ (by simpa using hl)]
  simp [tab, hi]

theorem tab_push (f : Fin n → α) (i : Fin n) :
    (tab f i.val).push (f i) = tab f (i.val+1) := by
  unfold tab
  rw [Array.ofFn_succ (n := i.val)]
  simp [i.isLt]

@[simp] theorem tab_full (f : Fin n → α) : tab f n = Array.ofFn f := by
  simp [tab]

theorem array_eq {a b : Array α} (size : a.size = b.size)
    (read : ∀ i < a.size, a[i]! = b[i]!) : a = b := by
  apply Array.ext size
  intro i ha hb
  simpa only [getElem!_pos a i ha, getElem!_pos b i hb] using read i ha

theorem set_read (a : Array α) (k : Nat) (x : α) (i : Nat) (hi : i < a.size) :
    (a.setIfInBounds k x)[i]! = if k = i then x else a[i]! := by
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_setIfInBounds hi, getElem!_pos a i hi]

theorem push_read (a : Array α) (x : α) (i : Nat) (hi : i < a.size+1) :
    (a.push x)[i]! = if i < a.size then a[i]! else x := by
  rw [getElem!_pos _ _ (by simpa using hi), Array.getElem_push]
  split <;> simp_all [getElem!_pos]

omit [Inhabited α] in
theorem loop {f : α → Nat → α} (a : Nat) (u : α) (P : Nat → α → Prop)
    (init : P 0 u) (step : ∀ i : Fin n, ∀ v, P i.val v → P (i.val+1) (f v (a+i.val))) :
    P n ((List.range' a n).foldl f u) := by
  suffices ∀ k ≤ n, P k ((List.range' a k).foldl f u) from this n le_rfl
  intro k hk
  induction k with
  | zero => exact init
  | succ k ih =>
    rw [List.range'_1_concat, List.foldl_append]
    exact step ⟨k,hk⟩ _ (ih (by omega))

omit [Inhabited α] in
theorem loopM {f : α → Nat → Option α} (a : Nat) (u : α) (P : Nat → α → Prop)
    (init : P 0 u) (step : ∀ i : Fin n, ∀ v, P i.val v →
      ∃ w, f v (a+i.val) = some w ∧ P (i.val+1) w) :
    ∃ v, (List.range' a n).foldlM f u = some v ∧ P n v := by
  suffices ∀ k ≤ n, ∃ v, (List.range' a k).foldlM f u = some v ∧ P k v from this n le_rfl
  intro k hk
  induction k with
  | zero => exact ⟨_,rfl,init⟩
  | succ k ih =>
    obtain ⟨v,hv,p⟩ := ih (by omega)
    obtain ⟨w,hw,pw⟩ := step ⟨k,hk⟩ v p
    refine ⟨w, ?_, pw⟩
    rw [List.range'_1_concat, List.foldlM_append, hv]
    simpa using hw

end MldsaGkr.Prover.Values
