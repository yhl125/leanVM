import MldsaGkr.Profiles.Schedule
import MldsaGkr.Security128.Budget

namespace MldsaGkr.Profiles
open Security128 (levelsOK)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def listPairs : List Level → List (Nat × Nat)
  | [] => []
  | lv :: rest => (listAt lv, (rest.head?.map listAt).getD 0) :: listPairs rest

/-- Test both the literal cutoff in the existing predicate and the cutoff
    at total log 30. They differ at depth 14. -/
abbrev LevelFacts (x : Variant) (p : Nat) : Prop :=
  let s := schedule x p
  levelsOK p true s.levels = true ∧ levelsOK (p+1) true s.levels = true ∧
  listPairs s.levels = (row x p).lists ∧ pairs s.ℓ₀ * (17+p) ≤ 2^29 ∧ 6*s.ℓ₀ ≤ 2^15 ∧
  WhirExt.roundListSumS s = (s.levels.map (fun lv => (levelConfig lv).fold * listAt lv)).sum ∧
  WhirExt.roundListSumS s = (row x p).lift ∧ WhirExt.roundListSumS s ≤ 62998

theorem levels_ok (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) : LevelFacts x p := by
  have all : (List.range' 4 20).all (fun i => decide (LevelFacts x i)) = true := by
    cases x <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p (in_range lo hi))

abbrev LevelUse (p : Nat) (pre rest : List Level) (lv : Level) : Prop :=
    let (k,r,f,a,t,_) := lv
    let next := (rest.head?.map listAt).getD 0
    let b := if pre.isEmpty then 56 else 55
    let q := Security128.charge 17 (queryPrice (2^(k+r)) a t next)
    f = (if pre.isEmpty then 6 else 4) ∧ foldPrice lv ≤ 2^b ∧
      q ≤ 2^(if p ≤ 14 then 64 else b) ∧ q ≤ 2^(if p ≤ 13 then 64 else b) ∧
      pairs next * k ≤ 2^29 ∧ (rest.isEmpty = true → k ≤ 5)

theorem level_use (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23)
    {pre rest : List Level} {lv : Level}
    (atLevel : (schedule x p).levels = pre ++ lv :: rest) :
    LevelUse p pre rest lv := by
  have tail (j : Nat) (xs : List Level) (first : Bool)
      (h : levelsOK j first (xs ++ lv :: rest) = true) :
      levelsOK j (xs.isEmpty && first) (lv :: rest) = true := by
    induction xs generalizing first with
    | nil => simpa using h
    | cons v xs ih =>
      simp only [List.cons_append, levelsOK, Bool.and_eq_true] at h
      simpa using ih false h.2
  obtain ⟨h,h',_⟩ := levels_ok x lo hi
  rw [atLevel] at h h'
  have lit := tail p pre true h
  have actual := tail (p+1) pre true h'
  rw [Bool.and_true, levelsOK] at lit actual
  have a := of_decide_eq_true ((Bool.and_eq_true _ _).mp lit).1
  have b := of_decide_eq_true ((Bool.and_eq_true _ _).mp actual).1
  simp only [show p+1 ≤ 14 ↔ p ≤ 13 by omega] at b
  exact ⟨a.1,a.2.1,a.2.2.1,b.2.2.1,a.2.2.2⟩

end MldsaGkr.Profiles
