module
public import MLDSA.Spec.Encoding
import all MLDSA.Spec.Encoding
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Convert

@[expose] public section

namespace MldsaGkr.Rows.HintDecoder
open MLDSA.Spec

def mark (h : Hint) (i : Nat) (xs : List Nat) : Hint :=
  xs.foldl (fun h x => h.set! i ((h[i]!).set! x true)) h

theorem get_mark (h : Hint) (i : Nat) (xs : List Nat) (r c : Nat)
    (hr : r < k) (hc : c < n) :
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

def rowRun (y : Bytes) (i first : Nat) (js : List Nat) (h : Hint) (index : Nat) :
    Option (Option Hint × Hint × Nat) :=
  forIn js (none, h, index) fun j s =>
    if j > first && y[j-1]!.toNat ≥ y[j]!.toNat then none
    else some (.yield (none, s.2.1.set! i ((s.2.1[i]!).set! y[j]!.toNat true), s.2.2+1))

def ordered (y : Bytes) (first j : Nat) : Bool :=
  !(j > first && y[j-1]!.toNat ≥ y[j]!.toNat)

theorem rowRun_eq (y : Bytes) (i first : Nat) (js : List Nat) (h : Hint) (index : Nat) :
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

def rowOK (y : Bytes) (a b : Nat) : Bool :=
  decide (a ≤ b ∧ b ≤ ω) && (List.range' a (b-a)).all (ordered y a)

def rowStep (y : Bytes) (s : Hint × Nat) (i : Nat) : Option (Hint × Nat) :=
  let last := y[ω+i]!.toNat
  if rowOK y s.2 last then some (mark s.1 i (segment y s.2 last), last) else none

def paddingOK (y : Bytes) (index : Nat) : Bool :=
  (List.range' index (ω-index)).all fun i => y[i]! == 0

def unpackModel (y : Bytes) : Option Hint := do
  if y.size != ω+k then none else do
    let s ← (List.range k).foldlM (rowStep y) (Vector.replicate k (Vector.replicate n false), 0)
    if paddingOK y s.2 then some s.1 else none

theorem forIn_lift {α σ : Type} (xs : List α) (s : σ) (f : σ → α → Option σ) :
    forIn xs ((none : Option Hint), s)
      (fun a st => (f st.2 a).map (fun t => ForInStep.yield (none, t))) =
      (xs.foldlM f s).map (fun t => (none, t)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.forIn_cons, List.foldlM_cons]
    cases hf : f s a <;> simp [ih]

theorem paddingLoop (y : Bytes) (js : List Nat) :
    forIn js ((none : Option Hint), ()) (fun i _ =>
      if y[i]! != 0 then none else some (ForInStep.yield (none, ()))) =
    if js.all (fun i => y[i]! == 0) then some (none, ()) else none := by
  induction js with
  | nil => rfl
  | cons i js ih =>
    simp only [List.forIn_cons, List.all_cons]
    by_cases hz : y[i]! = 0
    · simpa [hz] using ih
    · simp [hz]

def outerStep (y : Bytes) (i : Nat) (s : Option Hint × Hint × Nat) :
    Option (ForInStep (Option Hint × Hint × Nat)) :=
  if y[ω+i]!.toNat < s.2.2 || y[ω+i]!.toNat > ω then none else do
    let t ← rowRun y i s.2.2 (List.range' s.2.2 (y[ω+i]!.toNat-s.2.2)) s.2.1 s.2.2
    match t.1 with
    | some r => some (.done (some r, t.2))
    | none => some (.yield (none, t.2))

theorem outerStep_eq (y : Bytes) :
    outerStep y = fun i s => (rowStep y s.2 i).map (fun t => ForInStep.yield (none, t)) := by
  funext i s
  obtain ⟨_, h, index⟩ := s
  simp only [outerStep, rowRun_eq]
  by_cases hc : index ≤ y[ω+i]!.toNat ∧ y[ω+i]!.toNat ≤ ω
  · have hi : index + (y[ω+i]!.toNat-index) = y[ω+i]!.toNat := by lia
    simp [rowStep, rowOK, hc, segment, hi, show ¬ y[ω+i]!.toNat < index by lia,
      show ¬ ω < y[ω+i]!.toNat by lia]
    split <;> rfl
  · have hb : y[ω+i]!.toNat < index ∨ ω < y[ω+i]!.toNat := by lia
    simp [rowStep, rowOK, hc, hb]

theorem unpack_eq (y : Bytes) : HintBitUnpack y = unpackModel y := by
  simp only [HintBitUnpack, Std.Legacy.Range.forIn_eq_forIn_range',
    Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  simp only [pure, bind, Option.bind]
  convert_to (if y.size != ω+k then none else do
    let s ← forIn (List.range' 0 (k-0))
      (none, Vector.replicate k (Vector.replicate n false), 0) (outerStep y)
    match s.1 with
    | some r => some r
    | none => do
      let p ← forIn (List.range' s.2.2 (ω-s.2.2)) ((none : Option Hint), ())
        (fun i _ => if y[i]! != 0 then none else some (.yield (none, ())))
      match p.1 with
      | some r => some r
      | none => some s.2.1) = unpackModel y using 1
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
        funext p
        rcases p with ⟨o, u⟩
        cases o <;> rfl
      · rfl
  rw [outerStep_eq]
  simp only [forIn_lift, paddingLoop, Nat.sub_zero, ← List.range_eq_range']
  unfold unpackModel paddingOK
  split
  · rfl
  · cases hf : (List.range k).foldlM (rowStep y)
        (Vector.replicate k (Vector.replicate n false), 0) <;> simp
    split <;> rfl

def ofPositions (xs : List Nat) : Vector Bool n :=
  Vector.ofFn fun j => decide (j.val ∈ xs)

def count (y : Bytes) (i : Nat) : Nat := y[ω+i]!.toNat

def decoded (y : Bytes) : Hint :=
  mark (mark (mark (mark (Vector.replicate k (Vector.replicate n false))
    0 (segment y 0 (count y 0)))
    1 (segment y (count y 0) (count y 1)))
    2 (segment y (count y 1) (count y 2)))
    3 (segment y (count y 2) (count y 3))

def valid (y : Bytes) : Prop :=
  y.size = ω+k ∧ rowOK y 0 (count y 0) = true ∧
  rowOK y (count y 0) (count y 1) = true ∧
  rowOK y (count y 1) (count y 2) = true ∧
  rowOK y (count y 2) (count y 3) = true ∧ paddingOK y (count y 3) = true

instance (y : Bytes) : Decidable (valid y) := inferInstanceAs (Decidable (_ ∧ _))

theorem unpack_normal (y : Bytes) :
    HintBitUnpack y = if valid y then some (decoded y) else none := by
  rw [unpack_eq]
  have range4 : List.range k = [0,1,2,3] := rfl
  simp only [unpackModel, range4, List.foldlM_cons, List.foldlM_nil, rowStep]
  unfold valid decoded count
  split_ifs <;> simp_all
  split_ifs <;> simp_all
  split_ifs <;> simp_all


theorem unpack_iff (y : Bytes) (h : Hint) :
    HintBitUnpack y = some h ↔ valid y ∧ decoded y = h := by
  rw [unpack_normal]
  split_ifs <;> simp_all

theorem decoded_row (y : Bytes) (i : Fin k) :
    (decoded y)[i] = ofPositions
      (segment y (if i.val = 0 then 0 else count y (i.val-1)) (count y i.val)) := by
  apply Vector.ext
  intro c hc
  have hi := i.isLt
  have hh : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by revert i; decide
  have base : (Vector.replicate k (Vector.replicate n false))[i.val]![c]! = false := by
    simp [getElem!_pos, hi, hc]
  simp only [decoded]
  have eqget (h : Hint) : h[i][c] = h[i.val]![c]! := by simp [getElem!_pos, hc]
  simp only [eqget, get_mark _ _ _ _ _ hi hc]
  simp only [base, Bool.or_false]
  rcases hh with h | h | h | h <;>
    simp [h, ofPositions, k]

end MldsaGkr.Rows.HintDecoder
