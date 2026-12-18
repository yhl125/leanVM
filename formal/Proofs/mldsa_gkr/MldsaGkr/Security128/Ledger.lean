import MldsaGkr.Security128.Front
import MldsaGkr.Security128.Outer.Prices
import MldsaGkr.Extraction.Scheduled.Bound

namespace MldsaGkr.Security128
open MldsaGkr.Extraction.Scheduled MldsaGkr.Verifier

/-- Round upwards once per group after applying its effective work. -/
def charge (g num : ℕ) := (num + 2^min g 64 - 1) / 2^min g 64

def subtotal (p : ℕ) :=
  let s := generated p
  Census.classWeight charge (prices s s.ℓ₀)

def allowance (p : ℕ) := 2 ^ max 15 (p+2)

def coefficient (p : ℕ) := Outer.units + subtotal p + WhirExt.roundListSumS (generated p)
  + (2^19 + 99 + 2 + 3)

/-- Upper bound for verifier calls, raw sum and exact linear coefficient, in depth order. -/
def records : List (ℕ × ℕ × ℕ) := [
  (8956, 4136705694683087551343152, 48092616695165328845),
  (9544, 5292028525434259415545353, 56851376823737682623),
  (10208, 3774151877808505362794117, 45349647086295060259),
  (10918, 3889212981813698754924397, 46240510099504441926),
  (12032, 4332719945041005245384307, 49652072424342942839),
  (13160, 5384251442903313730172311, 57728599664542411880),
  (14824, 4163673646195446620465084, 48477195673659398847),
  (17533, 3837031888770136982019743, 46015855505703653763),
  (22537, 4218516264371528239968449, 48992503498942991894),
  (31394, 4853930048076594781900746, 53895033980998894424),
  (48482, 5107773423560761897330021, 55877862267235167217),
  (82642, 11850667117107420645004, 17070803256373487108),
  (149213, 10777732809835006304880, 17098917200632807335),
  (281035, 12989727700240336114150, 17169447286575162071),
  (543964, 12799942122352203867669, 17221302652351794623),
  (1069051, 13226596753211269478788, 17259509620603379050),
  (2118734, 14547062283477424041527, 17397306186939802706),
  (4216749, 17476953871941554870870, 17397609001010934270),
  (8411991, 17144998017829087458077, 17394645366057321499),
  (16801553, 20848821115502513796437, 17432529376265284249),
  (33580435, 17956360648101648260566, 17531851205270701585)]

def record (p : ℕ) := records[p-4]?.getD (0,0,0)
def worst : ℕ := 57728599664542411880

/-- Each block of levelPrices has a fold, a single 17-bit query and either
    the next out-of-domain check or the terminal tail. Depths above 14 keep the private caps. -/
def levelsOK (p : ℕ) (first : Bool) : List Level → Bool
  | [] => true
  | lv :: rest =>
    let (k,r,f,a,t,_) := lv
    let next := (rest.head?.map listAt).getD 0
    let b := if first then 56 else 55
    decide (f = (if first then 6 else 4) ∧ foldPrice lv ≤ 2^b ∧
      charge 17 (queryPrice (2^(k+r)) a t next) ≤ 2^(if p ≤ 14 then 64 else b) ∧
      pairs next * k ≤ 2^29 ∧ (rest.isEmpty = true → k ≤ 5)) && levelsOK p false rest

def rowOK (p : ℕ) (r : Price) : Bool :=
  decide (r.numerator ≤ charge r.work r.numerator * 2^min r.work 64 ∧
    charge r.work r.numerator ≤ subtotal p)

def audit (p : ℕ) : Bool :=
  let s := generated p
  let v := (record p).1
  decide (pairs s.ℓ₀ * (16+p) ≤ 2^29 ∧ 6*s.ℓ₀ ≤ 2^15 ∧
    s.levels.length ≤ 9 ∧ WhirExt.roundListSumS s ≤ 62998 ∧
    QV s ≤ v ∧ max 12767 (max v 512) + 1 ≤ allowance p ∧ allowance p ≤ 2^26 ∧
    S s s.ℓ₀ = (record p).2.1 ∧ coefficient p = (record p).2.2 ∧
    coefficient p ≤ worst ∧ (coefficient p = worst ↔ p = 9)) &&
    levelsOK p true s.levels && (prices s s.ℓ₀).all (rowOK p)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem audited {p} (lo : 4 ≤ p) (hi : p ≤ 24) : audit p = true := by
  interval_cases p <;> decide +kernel

theorem plain128 {p} (lo : 4 ≤ p) (hi : p ≤ 24) :
    let s := generated p
    (p ≤ 14 → LeanVM.Parameters.Whir.ladder (16+p) 1 = some (config s)) ∧
    pairs s.ℓ₀ * (16+p) ≤ 2^29 ∧ 6*s.ℓ₀ ≤ 2^15 ∧ s.levels.length ≤ 9 ∧
    levelsOK p true s.levels = true ∧ WhirExt.roundListSumS s ≤ 2^16 := by
  have h := audited lo hi
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b,c,d,_⟩,v⟩,_⟩ := h
  exact ⟨config_matches_stock_ladder lo,a,b,c,v,d.trans (by decide)⟩

theorem accounts {p} (lo : 4 ≤ p) (hi : p ≤ 24) :
    let s := generated p
    let v := (record p).1
    QV s ≤ v ∧ max 12767 (max v 512) + 1 ≤ allowance p ∧ allowance p ≤ 2^26 ∧
    S s s.ℓ₀ = (record p).2.1 ∧ coefficient p = (record p).2.2 ∧
    coefficient p ≤ worst ∧ (coefficient p = worst ↔ p = 9) := by
  have h := audited lo hi
  simp only [audit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2.2.2.2

theorem by_occurrence {n} (tag : validCount n) :
    let s := generated (depth n)
    ((occurrences s s.ℓ₀).map (fun r => charge r.work r.numerator)).sum = subtotal (depth n) :=
  Census.census_eq (depth_ge n) (profile n tag.1 tag.2).property _ charge

/-- 192-66 = 126. The strict inequality excludes a 127-bit uniform level. -/
theorem floor_bits {n} (tag : validCount n) :
    coefficient (depth n) ≤ worst ∧
    (coefficient (depth n) = worst ↔ 257 ≤ n ∧ n ≤ 512) ∧
    2^65 < worst ∧ worst ≤ 2^66 ∧ 192-66 = (126:ℕ) := by
  obtain ⟨_,_,_,_,_,a,b⟩ := accounts (depth_ge n) (by have := tag.2; omega)
  refine ⟨a,b.trans ?_,by decide,by decide,by decide⟩
  have := depth_le_iff n 8
  have := depth_le_iff n 9
  omega

/-- Square-root convention only. This arithmetic makes no quantum oracle assertion. -/
theorem qrom_convention : 2 * 63 = (126:ℕ) ∧ 2 * 64 = (128:ℕ) := by decide

end MldsaGkr.Security128
