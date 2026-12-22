module
public import InnerProver.Support.Params
import all InnerProver.Support.Params
public meta import Mathlib.Tactic.Convert

@[expose] public section

namespace MLDSA.Lemmas.Parametric.Hints
open MLDSA.Spec

-- Algorithm 21.1–15. Generalize the row decoder to an arbitrary number of rows.
abbrev Grid (rows : Nat) := Vector (Vector Bool n) rows

variable {rows : Nat}

def mark (h : Grid rows) (i : Nat) (xs : List Nat) : Grid rows :=
  xs.foldl (fun h x => h.set! i ((h[i]!).set! x true)) h

theorem get_mark (h : Grid rows) (i : Nat) (xs : List Nat) (r c : Nat)
    (hr : r < rows) (hc : c < n) :
    (mark h i xs)[r]![c]! = (decide (r = i ∧ c ∈ xs) || h[r]![c]!) := by
  induction xs generalizing h with
  | nil => simp [mark]
  | cons x xs ih =>
    change (mark (h.set! i ((h[i]!).set! x true)) i xs)[r]![c]! = _
    rw [ih]
    by_cases hi : i = r
    · subst i
      simp [getElem!_pos, hr, hc, Vector.getElem_set!, List.mem_cons]
      grind
    · simp [getElem!_pos, hr, hc, hi, Ne.symm hi]

def rowRun (y : Bytes) (i first : Nat) (js : List Nat) (h : Grid rows) (index : Nat) :
    Option (Option (Grid rows) × Grid rows × Nat) :=
  forIn js (none, h, index) fun j s =>
    if j > first && y[j-1]!.toNat ≥ y[j]!.toNat then none
    else some (.yield (none, s.2.1.set! i ((s.2.1[i]!).set! y[j]!.toNat true), s.2.2+1))

def ordered (y : Bytes) (first j : Nat) : Bool :=
  !(j > first && y[j-1]!.toNat ≥ y[j]!.toNat)

theorem rowRun_eq (y : Bytes) (i first : Nat) (js : List Nat) (h : Grid rows) (index : Nat) :
    rowRun y i first js h index =
      if js.all (ordered y first) then
        some (none, mark h i (js.map fun j => y[j]!.toNat), index + js.length)
      else none := by
  induction js generalizing h index with
  | nil => simp [rowRun, mark]
  | cons j js ih =>
    simp only [rowRun, List.forIn_cons]
    split
    · simp_all [ordered]
    · change rowRun y i first js _ _ = _
      rw [ih]
      simp_all [ordered, mark, Nat.add_comm]
      grind

def segment (y : Bytes) (a b : Nat) : List Nat :=
  (List.range' a (b-a)).map fun j => y[j]!.toNat

variable (limit : Nat)

def rowOK (y : Bytes) (a b : Nat) : Bool :=
  decide (a ≤ b ∧ b ≤ limit) && (List.range' a (b-a)).all (ordered y a)

def rowStep (y : Bytes) (s : Grid rows × Nat) (i : Nat) : Option (Grid rows × Nat) :=
  let last := y[limit+i]!.toNat
  if rowOK limit y s.2 last then some (mark s.1 i (segment y s.2 last), last) else none

-- Algorithm 21.16–20.
def paddingOK (y : Bytes) (index : Nat) : Bool :=
  (List.range' index (limit-index)).all fun i => y[i]! == 0

def unpackModel (rows : Nat) (y : Bytes) : Option (Grid rows) := do
  if y.size != limit+rows then none else do
    let s ← (List.range rows).foldlM (rowStep limit y) (Vector.replicate rows (Vector.replicate n false), 0)
    if paddingOK limit y s.2 then some s.1 else none

theorem forIn_lift {α σ : Type} (xs : List α) (s : σ) (f : σ → α → Option σ) :
    forIn xs ((none : Option (Grid rows)), s)
      (fun a st => (f st.2 a).map (fun t => ForInStep.yield (none, t))) =
      (xs.foldlM f s).map (fun t => (none, t)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, List.foldlM_cons]
    cases hf : f s a <;> simp [ih]

theorem paddingLoop (y : Bytes) (js : List Nat) :
    forIn js ((none : Option (Grid rows)), ()) (fun i _ =>
      if y[i]! != 0 then none else some (ForInStep.yield (none, ()))) =
    if js.all (fun i => y[i]! == 0) then some (none, ()) else none := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [List.forIn_cons, List.all_cons]
    by_cases hz : y[i]! = 0
    · simpa [hz] using ih
    · simp [hz]

def outerStep (y : Bytes) (i : Nat) (s : Option (Grid rows) × Grid rows × Nat) :
    Option (ForInStep (Option (Grid rows) × Grid rows × Nat)) :=
  if y[limit+i]!.toNat < s.2.2 || y[limit+i]!.toNat > limit then none else do
    let t ← rowRun y i s.2.2 (List.range' s.2.2 (y[limit+i]!.toNat-s.2.2)) s.2.1 s.2.2
    match t.1 with
    | some r => some (.done (some r, t.2))
    | none => some (.yield (none, t.2))

theorem outerStep_eq (y : Bytes) :
    outerStep (rows := rows) limit y = fun i s => (rowStep limit y s.2 i).map (fun t => ForInStep.yield (none, t)) := by
  funext i s
  obtain ⟨_, h, index⟩ := s
  simp only [outerStep, rowRun_eq]
  by_cases hc : index ≤ y[limit+i]!.toNat ∧ y[limit+i]!.toNat ≤ limit
  · have hi : index + (y[limit+i]!.toNat-index) = y[limit+i]!.toNat := by lia
    simp [rowStep, rowOK, hc, segment, hi, show ¬ y[limit+i]!.toNat < index by lia,
      show ¬ limit < y[limit+i]!.toNat by lia]
    split <;> rfl
  · have hb : y[limit+i]!.toNat < index ∨ limit < y[limit+i]!.toNat := by lia
    simp [rowStep, rowOK, hc, hb]

-- Algorithm 21.1–20. Normalize the decoding loop, including all early exits.
theorem unpack_eq (p : Params) (_hp : p.Admissible) (y : Bytes) :
    p.HintBitUnpack y = unpackModel p.ω p.k y := by
  simp only [Params.HintBitUnpack, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  simp only [pure, bind, Option.bind]
  convert_to (if y.size != p.ω+p.k then none else do
    let s ← forIn (List.range' 0 (p.k-0))
      (none, Vector.replicate p.k (Vector.replicate n false), 0) (outerStep p.ω y)
    match s.1 with
    | some r => some r
    | none => do
      let z ← forIn (List.range' s.2.2 (p.ω-s.2.2)) ((none : Option (Grid p.k)), ())
        (fun i _ => if y[i]! != 0 then none else some (.yield (none, ())))
      match z.1 with
      | some r => some r
      | none => some s.2.1) = unpackModel p.ω p.k y using 1
  · congr 3
    · funext i s
      simp [outerStep, rowRun, bind, Option.bind]
      congr 2
      funext t
      rcases t with ⟨o, h, idx⟩
      cases o <;> rfl
    · funext s
      rcases s with ⟨o, h, idx⟩
      cases o
      · simp [bind, Option.bind]
        congr 1
        funext z
        rcases z with ⟨o, u⟩
        cases o <;> rfl
      · rfl
  rw [outerStep_eq]
  simp only [forIn_lift, paddingLoop, Nat.sub_zero, ← List.range_eq_range']
  unfold unpackModel paddingOK
  split
  · rfl
  · cases hf : (List.range p.k).foldlM (rowStep p.ω y)
        (Vector.replicate p.k (Vector.replicate n false), 0) <;> simp
    split <;> rfl

end MLDSA.Lemmas.Parametric.Hints
