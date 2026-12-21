import MldsaGkr.Profiles.Transcript

namespace MldsaGkr.Profiles
open MldsaGkr.Verifier
open Census (Earns Weight classWeight)
variable {p : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def ringFor (mu l b : Nat) : List Price :=
  [⟨max (pairs l * mu) (pairs b * mu),0,1⟩, ⟨max (6*l) (6*b),0,1⟩]

def pricesFor (mu : Nat) (ps : List Price) (s : Schedule p) (b : Nat) :=
  ps ++ ringFor mu s.ℓ₀ b ++ levelPrices s.levels

def scanRows (s : Schedule p) (os : List Op) (fs : List Nat) (initial : Nat) :=
  rowsFrom s ⟨fs,0,some 0,initial⟩ os

theorem prices_44 (s : Schedule p) (b : Nat) :
    ringPrices p s.ℓ₀ b = ringFor (16+p) s.ℓ₀ b ∧
    prices s b = pricesFor (16+p) (frontPrices p) s b ∧
    occurrences s b = scanRows s (fullOps s) (frontCosts p (max b s.ℓ₀)) (rootFee p (max b s.ℓ₀)) :=
  ⟨rfl,rfl,rfl⟩

def ledger (x : Variant) (p : Nat) :=
  let s := schedule x p
  pricesFor (17+p) (front x p) s s.ℓ₀

def lead (p l : Nat) := pairs l * (17+p)
def startFees (p l : Nat) := List.replicate 4 (lead p l) ++ (lead p l :: List.replicate (17+p) 0)
def endFees (l : Nat) := List.replicate 64 (6*l) ++ List.replicate 32 0
def fees (x : Variant) (p l : Nat) :=
  startFees p l ++ (exchanges x p).flatMap Exchange.fees ++ endFees l ++ [0]

/-- Only the WHIR suffix uses the old census index. Its log is 16+(p+1) = 17+p.
    All front dimensions, header fields and count bounds retain the original p. -/
def suffixSchedule (x : Variant) (p : Nat) : Schedule (p+1) := ⟨(schedule x p).levels⟩

def eventsFor (x : Variant) (p b : Nat) :=
  let s := schedule x p
  let l := max b s.ℓ₀
  scanRows (suffixSchedule x p) (prefixOpsFor x p ++ [.draw] ++ whirOps (17+p) 0 (config s))
    (fees x p l) (lead p l)

def events (x : Variant) (p : Nat) := eventsFor x p (schedule x p).ℓ₀

theorem exchange_bill (w : Weight) (es : List Exchange)
    (h : es.all (fun e => decide (0 < e.inputs ∧ 0 < e.draws)) = true) :
    Earns w (es.flatMap Exchange.ops) (es.flatMap Exchange.fees) (total w (es.map Exchange.pair)) := by
  induction es with
  | nil => exact Earns.empty w
  | cons e es ih =>
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have step := Census.reads_draws w h.1.1 h.1.2 e.fee 0
    exact (step.iterate e.times).append (ih h.2)

theorem front_bill (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) (l : Nat) (w : Weight) :
    Earns w (prefixOpsFor x p ++ [.draw]) (fees x p l)
      (classWeight w (front x p) + w 0 (lead p l) + w 0 (6*l)) := by
  have first : Earns w (headOps p) (startFees p l) (w 0 (lead p l)) := by
    have h := (Census.read w 4 (lead p l)).append
      (Census.boundary_draws w (o:=.commit (p+12) 64) rfl (by omega : 0 < 17+p) (lead p l) 0)
    rw [Nat.zero_add] at h
    exact h
  have mid := exchange_bill w _ (exchange_facts x lo hi).1
  rw [exchange_total x lo hi] at mid
  have last := Census.reads_draws w (by decide : 0 < 64) (by decide : 0 < 32) (6*l) 0
  have bill := ((first.append mid).append last).more (by rw [List.getLast?_append]; rfl)
  rw [Nat.add_comm (w 0 (lead p l))] at bill
  exact bill

theorem no_query (x : Variant) (p : Nat) :
    (prefixOpsFor x p ++ [Op.draw]).count .query = 0 := by
  apply List.count_eq_zero.mpr
  simp [prefixOpsFor,headOps,Exchange.ops,reads,draws]

theorem scan_total (s : Schedule p) (hs : Checked p s) (w : Weight)
    (os : List Op) (fs : List Nat) (initial cost : Nat) (h : Earns w os fs cost)
    (no : os.count .query = 0) :
    ((scanRows s (os ++ whirOps (16+p) 0 (config s)) fs initial).map
      (fun r => w r.work r.numerator)).sum = cost + classWeight w (levelPrices s.levels) := by
  let opening := whirOps (16+p) 0 (config s)
  let st := (0,w 0 initial)
  have len : fs.length ≤ (os ++ opening).length := by rw [←h.length, List.length_append]; omega
  have input := Census.charge_scan s w ⟨fs,0,some 0,initial⟩ (os++opening) 0
  change 0 + ((scanRows s (os++opening) fs initial).map _).sum =
    (Census.scan w (os++opening) (fs.take (os++opening).length ++ Census.openingFees s
      (0+((os++opening).take fs.length).count .query) ((os++opening).drop fs.length)) st).1 at input
  rw [Nat.zero_add, List.take_of_length_le len, ←h.length, List.take_left, List.drop_left,
      no, Nat.zero_add] at input
  have whir := Census.levels_weight s w (done:=0) (i:=0) (List.drop_zero (l:=s.levels))
    (by simpa only [Checked,Nat.sub_zero] using hs : check true (16+p-0) 1 s.levels = true)
  exact input.trans (((h.append whir).total st).trans (Nat.zero_add _))

/-- Every additive statistic of work and numerator agrees with the compressed
    ledger, counting the two joined messages just once each. -/
theorem census_eq_for (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) (b : Nat) (w : Weight) :
    ((eventsFor x p b).map (fun r => w r.work r.numerator)).sum =
      classWeight w (pricesFor (17+p) (front x p) (schedule x p) b) := by
  have eq : 16+(p+1) = 17+p := by omega
  have hc : Checked (p+1) (suffixSchedule x p) := by
    unfold Checked
    rw [eq]
    exact (checked x lo hi).1
  let l := max b (schedule x p).ℓ₀
  have h := scan_total _ hc w _ _ (lead p l) _ (front_bill x lo hi l w) (no_query x p)
  rw [eq] at h
  rw [pricesFor,Census.classWeight_append,Census.classWeight_append]
  have rings (k : Nat) : classWeight w (ringFor (17+p) k b) =
      w 0 (lead p (max b k)) + w 0 (6*max b k) := by
    have mono : Monotone pairs := by
      intro i j hij
      unfold pairs
      gcongr
    rw [max_comm b k]
    simp [classWeight,ringFor,lead, ← mono.map_max]
  rw [rings,←Nat.add_assoc]
  exact h

theorem census_eq (x : Variant) (lo : 4 ≤ p) (hi : p ≤ 23) (w : Weight) :
    ((events x p).map (fun r => w r.work r.numerator)).sum = classWeight w (ledger x p) :=
  census_eq_for x lo hi (schedule x p).ℓ₀ w

end MldsaGkr.Profiles
