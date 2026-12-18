import MldsaGkr.Contraction.Basis

/-! Only the support keys are deduplicated. Every occurrence contributes to the inside sum. -/
namespace MldsaGkr.Contraction

variable {E A : Type}
abbrev Tap := Nat × Nat
abbrev Block (E : Type) := E × List Tap
abbrev Table (E : Type) := Nat → E

def keys (ts : List Tap) := (ts.map Prod.fst).dedup

section
variable [Add E] [Mul E] [Zero E]

def groupDot (a b : Table E) (ts : List Tap) : E :=
  ((keys ts).map fun i => a i *
    ((ts.filter (fun t => decide (i = t.1))).map fun t => b t.2).sum).sum

def join (a b : Table E) (ts : List Tap) : E :=
  if (keys ts).length ≤ (keys (ts.map Prod.swap)).length then groupDot a b ts
  else groupDot b a (ts.map Prod.swap)

def signals (a : Table E) (blocks : List (Block E)) : List (Nat × E) :=
  blocks.flatMap fun c => c.2.map fun t => (t.2, c.1 * a t.1)

def contracted (a b : Table E) (blocks : List (Block E)) : E :=
  (blocks.map fun c => c.1 * join a b c.2).sum

def collect (vs : List (Nat × E)) (j : Nat) : E :=
  (vs.map fun v => if j = v.1 then v.2 else 0).sum

def scatter (w : Nat) (vs : List (Nat × E)) : Array E :=
  vs.foldl (fun acc v => acc.modify v.1 (· + v.2)) (Array.replicate w 0)

def read (v : Array E) (j : Nat) : E := v[j]?.getD 0

def dot (w : Nat) (a b : Table E) : E :=
  ((List.range w).map fun j => a j * b j).sum

end

variable [Field E]

theorem group_by_key (ks : List Nat) (hn : ks.Nodup) (vs : List A)
    (key : A → Nat) (f : A → E) :
    (ks.map fun k => (vs.map fun v => if k = key v then f v else 0).sum).sum =
      (vs.map fun v => if key v ∈ ks then f v else 0).sum := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, ih]
    rw [← List.sum_toFinset _ hn, Finset.sum_ite_eq']
    simp

theorem groupDot_eq (a b : Table E) (ts : List Tap) :
    groupDot a b ts = (ts.map fun t => a t.1 * b t.2).sum := by
  have inner (i : Nat) :
      a i * ((ts.filter (fun t => decide (i = t.1))).map fun t => b t.2).sum =
      (ts.map fun t => if i = t.1 then a t.1 * b t.2 else 0).sum := by
    rw [← List.sum_map_mul_left]
    induction ts with
    | nil => simp
    | cons t ts ih =>
      by_cases h : i = t.1
      · subst i
        simp [ih]
      · simp [h, ih]
  simp only [groupDot, inner]
  rw [group_by_key (keys ts) (List.nodup_dedup _) ts Prod.fst (fun t => a t.1 * b t.2)]
  congr 1
  apply List.map_congr_left
  intro t ht
  have h : t.1 ∈ keys ts := List.mem_dedup.mpr (List.mem_map_of_mem ht)
  rw [ite_eq_left h]

theorem port_identity (a b : Table E) (ts : List Tap) :
    join a b ts = (ts.map fun t => a t.1 * b t.2).sum := by
  unfold join
  split <;> simp only [groupDot_eq, List.map_map, Function.comp_def, Prod.fst_swap,
    Prod.snd_swap, mul_comm]

theorem scatter_read (w : Nat) (vs : List (Nat × E)) (j : Nat) :
    read (scatter w vs) j = if j < w then collect vs j else 0 := by
  induction vs using List.reverseRecOn with
  | nil => by_cases h : j < w <;> simp [scatter, read, collect, h]
  | append_singleton vs v ih =>
    have step : scatter w (vs ++ [v]) = (scatter w vs).modify v.1 (· + v.2) := by
      simp [scatter]
    have size : (scatter w vs).size = w := by
      clear ih step
      induction vs using List.reverseRecOn with
      | nil => simp [scatter]
      | append_singleton xs x hx => simpa only [scatter, List.foldl_append, List.foldl_cons,
          List.foldl_nil, Array.size_modify] using hx
    rw [step]
    by_cases hj : j < w
    · have h : j < (scatter w vs).size := size.symm ▸ hj
      simp only [read, Array.getElem?_modify, Array.getElem?_eq_getElem h, ite_eq_left hj,
        Option.getD_some] at ih ⊢
      by_cases he : v.1 = j <;> simp [he, Ne.symm, ih, collect, eq_comm] at *
    · have h : (scatter w vs).size ≤ j := by omega
      simp [read, Array.getElem?_modify, Array.getElem?_eq_none h, hj]

theorem transpose_dot (w : Nat) (a b : Table E) (blocks : List (Block E))
    (pad : ∀ j, w ≤ j → b j = 0) :
    dot w (read (scatter w (signals a blocks))) b = contracted a b blocks := by
  have gather (vs : List (Nat × E)) :
      dot w (read (scatter w vs)) b = (vs.map fun v => v.2 * b v.1).sum := by
    calc
      _ = ((List.range w).map fun j =>
            (vs.map fun v => if j = v.1 then v.2 * b v.1 else 0).sum).sum := by
        unfold dot
        congr 1
        apply List.map_congr_left
        intro j hj
        rw [scatter_read, ite_eq_left (List.mem_range.mp hj), collect, ← List.sum_map_mul_right]
        congr 1
        apply List.map_congr_left
        intro v _
        split <;> simp_all
      _ = _ := by
        rw [group_by_key _ List.nodup_range vs Prod.fst (fun v => v.2 * b v.1)]
        congr 1
        apply List.map_congr_left
        intro v _
        simp only [List.mem_range]
        split
        · rfl
        · rw [pad _ (by omega), mul_zero]
  rw [gather]
  simp only [signals, List.map_flatMap]
  simp only [List.flatMap_def, List.sum_flatten, List.map_map,
    Function.comp_def, contracted, port_identity, List.sum_map_mul_left, mul_assoc]

end MldsaGkr.Contraction
