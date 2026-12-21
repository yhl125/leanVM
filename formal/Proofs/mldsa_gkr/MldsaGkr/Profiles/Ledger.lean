import MldsaGkr.Profiles.Levels
import MldsaGkr.Profiles.Occurrences

namespace MldsaGkr.Profiles
open Census (classWeight)
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def rawSum (ps : List Price) := classWeight (fun _ n => n) ps
def roundedSum (ps : List Price) := classWeight Security128.charge ps

def coefficientFor {p : Nat} (s : Schedule p) (ps : List Price) :=
  Security128.Outer.units + roundedSum ps + WhirExt.roundListSumS s + (2^19 + 99 + 2 + 3)

theorem totals_44 (p : Nat) :
    let s := generated p
    let ps := prices s s.ℓ₀
    S s s.ℓ₀ = rawSum ps ∧ Security128.subtotal p = roundedSum ps ∧
    Security128.coefficient p = coefficientFor s ps := ⟨rfl,rfl,rfl⟩

def coefficient (x : Variant) (p : Nat) := coefficientFor (schedule x p) (ledger x p)

def paid (amount : Nat) (r : Price) :=
  let cost := Security128.charge r.work r.numerator
  decide (r.numerator ≤ 2^(min r.work 64+64) ∧
    r.numerator ≤ cost * 2^min r.work 64 ∧ cost ≤ amount)

abbrev AccountFacts (x : Variant) (p : Nat) : Prop :=
  let ps := ledger x p
  let r := row x p
  let c := coefficient x p
  let worst := (data x).worst
  rawSum ps = r.record.2.1 ∧ roundedSum ps = r.subtotal ∧ c = r.record.2.2 ∧
  c ≤ worst ∧ (c = worst ↔ p = 8) ∧ ps.all (paid r.subtotal) = true

theorem accounts (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) : AccountFacts x p := by
  have all : (List.range' 4 20).all (fun i => decide (AccountFacts x i)) = true := by
    cases x <;> decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p (in_range lo hi))

theorem all_prices (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23)
    {r : Price} (mem : r ∈ ledger x p) :
    r.margin ∧ r.numerator ≤ Security128.charge r.work r.numerator * 2^min r.work 64 ∧
    Security128.charge r.work r.numerator ≤ roundedSum (ledger x p) := by
  obtain ⟨_,eq,_,_,_,h⟩ := accounts x lo hi
  rw [eq]
  unfold Price.margin
  exact of_decide_eq_true (List.all_eq_true.mp h r mem)

theorem by_occurrence (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) :
    ((events x p).map Occurrence.numerator).sum = (row x p).record.2.1 ∧
    ((events x p).map (fun r => Security128.charge r.work r.numerator)).sum = (row x p).subtotal := by
  obtain ⟨a,b,_⟩ := accounts x lo hi
  exact ⟨(census_eq x lo hi (fun _ n => n)).trans a, (census_eq x lo hi Security128.charge).trans b⟩

theorem occurrence_class (x : Variant) {p : Nat} (lo : 4 ≤ p) (hi : p ≤ 23) {r : Occurrence}
    (mem : r ∈ events x p) :
    ∃ c ∈ ledger x p, c.work = r.work ∧ c.numerator = r.numerator ∧ 0 < c.repetitions := by
  let w : Census.Weight := fun g v => if g = r.work ∧ v = r.numerator then 1 else 0
  have one : 1 ∈ (events x p).map (fun t => w t.work t.numerator) :=
    List.mem_map.mpr ⟨r,mem,by simp [w]⟩
  by_contra missing
  have zero : classWeight w (ledger x p) = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hn
    by_cases eq : c.work = r.work ∧ c.numerator = r.numerator
    · have rep : c.repetitions = 0 := by
        by_contra bad
        exact missing ⟨c,hc,eq.1,eq.2,Nat.pos_of_ne_zero bad⟩
      simp [rep]
    · simp [w,eq]
  exact absurd (List.sum_eq_zero_iff.mp ((census_eq x lo hi w).trans zero) 1 one) (by decide)

theorem peak (x : Variant) {n : Nat} (tag : allowed 17 n) :
    coefficient x (depth n) ≤ (data x).worst ∧
    (coefficient x (depth n) = (data x).worst ↔ 129 ≤ n ∧ n ≤ 256) ∧
    2^65 < (data x).worst ∧ (data x).worst ≤ 2^66 := by
  obtain ⟨_,_,_,a,b,_⟩ := accounts x (depth_ge n) (by have := tag.2; omega)
  refine ⟨a,b.trans ?_,by cases x <;> decide,by cases x <;> decide⟩
  have := depth_le_iff n 7
  have := depth_le_iff n 8
  omega

end MldsaGkr.Profiles
