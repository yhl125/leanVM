import MldsaGkr.Rows.Parametric

namespace MldsaGkr.Rows.Parametric
open MLDSA.Spec

def matrixLog (p : Params) := if p.k = 6 then 14 else 15

-- Live length, log allocation, retained columns and local equations, in committed row order.
def regions (p : Params) : List (Nat × Nat × Nat × Nat) :=
  [(256*p.k,11,153,131),
   (256*p.l,11,if p.k = 6 then 123 else 122,if p.k = 6 then 105 else 104),
   (512*(p.k*p.l),matrixLog p,65,33),
   (264,9,if p.k = 6 then 41 else 39,if p.k = 6 then 27 else 25),
   (p.τ,6,11,0), (256*(p.τ+1),14,13,13),
   (p.ω,7,16*p.k+17,16*p.k+10),
   (1,0,if p.k = 6 then 92 else 125,if p.k = 6 then 50 else 69),
   (256*(p.k*p.l),matrixLog p-1,23,0)]

def dimensions (p : Params) := [16,15,15,15,13,20,19,14,matrixLog p+5,matrixLog p+4,
  12,12,6,15,11,6,9,11,2]

theorem sizes (p : Params) (hp : Wide p) :
    (regions p |>.map (·.2.2.2)).sum = (if p.k = 6 then 465 else 513) ∧
    (regions p |>.map (·.2.2.1)).sum + 11 = (if p.k = 6 then 645 else 707) ∧
    (regions p |>.map (·.2.1)).foldl max 0 = matrixLog p ∧
    (dimensions p).foldl max 0 = 20 ∧
    (∀ r ∈ regions p, 0 < r.1 ∧ r.1 ≤ 2^r.2.1) ∧
    256*p.k ≤ 2048 ∧ p.l+p.k ≤ 16 ∧ p.k ≤ 8 := by
  rcases hp with rfl | rfl <;> decide +kernel

def live (n i : Nat) := decide (i < n)

theorem blocks (n width i : Nat) (pos : 0 < width) :
    live (width*n) i = true ↔ i/width < n := by
  rw [live, decide_eq_true_eq, Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]

theorem last_live (n : Nat) (hn : 0 < n) :
    live n (n-1) = true ∧ ∀ i, live n i = false ↔ n ≤ i := by
  simp [live]; omega

theorem links (p : Params) (i : Nat) :
    live (256*(p.τ+1)) i = true ↔ i/256 ≤ p.τ := by
  rw [blocks _ _ _ (by decide), Nat.lt_succ_iff]

theorem next_link (p : Params) (i : Nat) :
    live (256*(p.τ+1)) (i+256) = true ↔ i/256 < p.τ := by
  rw [links, Nat.add_div_right _ (by decide : 0 < 256)]
  omega

-- Each product uses (number of blocks, rows per block, selected rows per block).
def masks (p : Params) : List (Nat × Nat × Nat) :=
  [(p.k*p.l,512,336), (1,512,264), (1,128,p.ω), (1,2^(matrixLog p-1),256*(p.k*p.l)),
    (1,64,p.τ), (1,2048,256*p.k)]

def inside (m : Nat × Nat × Nat) (i : Nat) :=
  decide (i/m.2.1 < m.1 ∧ i%m.2.1 < m.2.2)

theorem stride (m : Nat × Nat × Nat) (i : Nat) (pos : 0 < m.2.1) :
    inside m i = true ↔ i < m.2.1 * m.1 ∧ i%m.2.1 < m.2.2 := by
  rw [inside, decide_eq_true_eq, Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]

theorem one_block (s n i : Nat) (hn : n ≤ s) (hs : 0 < s) :
    inside (1,s,n) i = live n i := by
  apply Bool.eq_iff_iff.mpr
  rw [stride _ _ hs, live, decide_eq_true_eq, Nat.mul_one]
  exact ⟨fun h => (Nat.mod_eq_of_lt h.1) ▸ h.2, fun h =>
    ⟨h.trans_le hn, by rwa [Nat.mod_eq_of_lt (h.trans_le hn)]⟩⟩

theorem mask_values (p : Params) (hp : Wide p) (i : Nat) :
    (masks p).map (fun m => inside m i) =
      [decide (i/512 < p.k*p.l ∧ i%512 < 336), live 264 i, live p.ω i,
       live (256*(p.k*p.l)) i, live p.τ i, live (256*p.k) i] := by
  rcases hp with rfl | rfl <;>
    simp (disch := decide) only [masks, List.map_cons, List.map_nil, one_block] <;> rfl

theorem mask_ends (p : Params) (hp : Wide p) :
    ∀ m ∈ masks p, 0 < m.1 ∧ 0 < m.2.2 ∧ m.2.2 ≤ m.2.1 ∧
      inside m ((m.1-1)*m.2.1 + m.2.2-1) = true ∧
      inside m ((m.1-1)*m.2.1 + m.2.2) = false := by
  rcases hp with rfl | rfl <;> decide +kernel

def selectors (em eff active h : Bool) := [em,eff,active,true,true,h]

def leaf {R : Type} [One R] (m : Nat × Nat × Nat) (i : Nat)
    (sel : Nat → Bool) (factor : Nat → R) : R :=
  if inside m i then (if sel i then factor i else 1) else 1

theorem masked {R : Type} [One R] (m : Nat × Nat × Nat) (i : Nat)
    (sel : Nat → Bool) (factor : Nat → R) (h : inside m i = false ∨ sel i = false) :
    leaf m i sel factor = 1 := by
  rcases h with h | h <;> simp [leaf,h]

theorem leaf_ext {R : Type} [One R] (m : Nat × Nat × Nat) (s t : Nat → Bool) (x y : Nat → R)
    (h : ∀ i, inside m i = true → s i = t i ∧ (s i = true → x i = y i)) :
    (fun i => leaf m i s x) = (fun i => leaf m i t y) := by
  funext i
  unfold leaf
  split
  · rename_i hi
    rw [← (h i hi).1]
    split
    · exact (h i hi).2 (by assumption)
    · rfl
  · rfl

def extend {A : Type} (n : Nat) (xs : Fin n → A) (rest : Nat → A) (i : Nat) :=
  if h : i < n then xs ⟨i,h⟩ else rest i

theorem extend_iff {A : Type} (n limit : Nat) (hn : n ≤ limit) (xs : Fin n → A)
    (rest : Nat → A) (ok : Nat → A → Prop) (fill : ∀ i, n ≤ i → i < limit → ok i (rest i)) :
    (∀ i < limit, ok i (extend n xs rest i)) ↔ ∀ i : Fin n, ok i.val (xs i) := by
  constructor
  · intro h i
    simpa [extend,i.isLt] using h i.val (i.isLt.trans_le hn)
  · intro h i hi
    unfold extend
    split
    · exact h ⟨i, by assumption⟩
    · exact fill _ (by omega) hi

end MldsaGkr.Rows.Parametric
