module

public import Gadget.Netlist.Columns
import Mathlib.Tactic.Ring

@[expose] public section
namespace Gadget.Netlist

/-- In the coefficient ledger the empty key denotes the integer constant one. -/
def keyValue (v : Bits) (f : Form) : ℤ := if f = [] then 1 else value v f

def expand : Form × ℤ → Linear
  | ([], _) => []
  | ([0], w) => [([], w)]
  | (0 :: j :: js, w) => [([], w), (j :: js, -w)]
  | (f, w) => [(f, w)]

def ledger (v : Bits) (l : Linear) : ℤ := (l.map fun (f,w) => w * keyValue v f).sum

private theorem expand_value (v : Bits) (one : v 0 = true) (a : Form × ℤ) :
    ledger v (expand a) = a.2 * value v a.1 := by
  rcases a with ⟨f,w⟩
  cases f with
  | nil => simp [expand, ledger, value, parity]
  | cons i xs =>
    cases i with
    | succ i => simp [expand, ledger, keyValue]
    | zero =>
      cases xs with
      | nil => simp [expand, ledger, keyValue, value, parity, one]
      | cons j js =>
        change w * 1 + (-w * value v (j :: js) + 0) = w * ((v 0 ^^ parity v (j :: js)).toNat : ℤ)
        rw [one]
        unfold value
        cases parity v (j :: js) <;> simp

theorem expanded (v : Bits) (one : v 0 = true) (l : Linear) :
    ledger v (l.flatMap expand) = total v l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simpa [ledger, total] using congrArg₂ (· + ·) (expand_value v one a) ih

/-- Bucket selection only optimizes grouping. Every coefficient is checked even on a hash collision. -/
def addCoefficient (e : Form × ℤ) : Linear → Linear
  | [] => [e]
  | (f,w)::xs => if e.1 = f then (f,e.2+w)::xs else (f,w)::addCoefficient e xs

private theorem add_ledger (v : Bits) (e : Form × ℤ) (xs : Linear) :
    ledger v (addCoefficient e xs) = e.2*keyValue v e.1 + ledger v xs := by
  induction xs with
  | nil => cases e; simp [addCoefficient, ledger]
  | cons x xs ih =>
    rcases x with ⟨f,w⟩
    by_cases h : e.1 = f
    · simp [addCoefficient, h, ledger, add_mul, add_assoc]
    · simp only [addCoefficient, h, ↓reduceIte]
      change w * keyValue v f + ledger v (addCoefficient e xs) = _
      rw [ih]
      simp [ledger, add_left_comm]

private theorem collect_ledger (v : Bits) (xs : Linear) :
    ledger v (xs.foldr addCoefficient []) = ledger v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.foldr_cons, add_ledger, ih]; cases x; rfl

def bucketBit (n : Nat) (e : Form × ℤ) :=
  (e.1.foldl (fun a i => a*65599+i+1) 0).testBit n

def buckets (m : ℤ) : Nat → Linear → Bool
  | 0, xs => (xs.foldr addCoefficient []).all fun e => e.2 % m = 0
  | n+1, xs =>
    buckets m n (xs.filter (bucketBit n)) && buckets m n (xs.filter (fun e => !bucketBit n e))

private theorem split_ledger (v : Bits) (f : Form × ℤ → Bool) (xs : Linear) :
    ledger v (xs.filter f) + ledger v (xs.filter (fun e => !f e)) = ledger v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x <;> simp only [List.filter_cons, hx, Bool.not_false, Bool.not_true, ↓reduceIte]
    all_goals
      rcases x with ⟨k,w⟩
      simp [ledger] at ih ⊢
      lia

theorem buckets_zero {m : ℤ} (v : Bits) (n : Nat) (xs : Linear)
    (h : buckets m n xs = true) : ledger v xs ≡ 0 [ZMOD m] := by
  induction n generalizing xs with
  | zero =>
    rw [← collect_ledger]
    generalize he : xs.foldr addCoefficient [] = ls
    change (xs.foldr addCoefficient []).all _ = true at h
    rw [he] at h
    clear he
    induction ls with
    | nil => rfl
    | cons e es ih =>
      obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
      have h0 : e.2 ≡ 0 [ZMOD m] := by simpa [Int.ModEq] using of_decide_eq_true ha
      rcases e with ⟨f,w⟩
      simpa [ledger] using (h0.mul_right (keyValue v f)).add (ih hb)
  | succ n ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    rw [← split_ledger v (bucketBit n) xs]
    simpa using (ih _ hl).add (ih _ hr)

def balanced (m : ℤ) (xs : Linear) : Bool := buckets m 8 (xs.flatMap expand)

theorem balanced_eq {m : ℤ} {xs : Linear} (v : Bits) (one : v 0 = true)
    (h : balanced m xs = true) : total v xs ≡ 0 [ZMOD m] := by
  rw [← expanded v one]
  exact buckets_zero v _ _ h

theorem bit_number (v : Bits) (fs : List Form) (i : Nat) :
    (number v fs).testBit i = parity v (fs[i]?.getD []) := by
  induction fs generalizing i with
  | nil => simp [number, parity]
  | cons f fs ih =>
    cases i with
    | zero => simp [number]
    | succ i => simpa [number, Nat.testBit_bit_succ] using ih i

def terminalsCheck (g : Graph) : List Nat → List Form → List Form → Bool
  | [], [], [] => true
  | o::os, a::as, b::bs => g.computes [o] [] [] (xorF a b) && terminalsCheck g os as bs
  | _, _, _ => false

private theorem terminals_iff {g : Graph} (p : Public) (u : Bits) (one : g.value p u 0 = true)
    (os : List Nat) (as bs : List Form) (h : terminalsCheck g os as bs = true) :
    os.all (g.value p u) = true ↔ ∀ i < as.length,
      (number (g.value p u) as).testBit i ≠ (number (g.value p u) bs).testBit i := by
  induction os generalizing as bs with
  | nil =>
    cases as <;> cases bs <;> simp_all [terminalsCheck]
  | cons o os ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      cases bs with
      | nil => contradiction
      | cons b bs =>
        obtain ⟨hg, ht⟩ := Bool.and_eq_true_iff.mp h
        have he := g.computes_eq p u one hg
        change (g.value p u o ^^ false) = (parity _ (xorF a b) ^^ (false && false)) at he
        simp only [parity_xor, Bool.false_and, Bool.xor_false] at he
        rw [List.all_cons, Bool.and_eq_true, ih as bs ht, he]
        simp only [List.length_cons, number]
        constructor
        · rintro ⟨h0, hs⟩ (_ | i) hi
          · simpa using h0
          · simpa [Nat.testBit_bit_succ] using hs i (by lia)
        · intro hall
          exact ⟨by simpa using hall 0 (by lia), fun i hi => by simpa [Nat.testBit_bit_succ] using hall (i+1) (by lia)⟩

theorem offset_mod (x : ℤ) (n : Nat) : x - 1 ≡ x + 2^n - 1 [ZMOD 2^n] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨1, by ring⟩

structure ZeroCert where
  sums : List Form
  carries : List Form
  outputs : List Nat
  adders : List Adder

def ZeroCert.check (c : ZeroCert) (g : Graph) (n : Nat) (spec : Linear) : Bool :=
  decide (c.sums.length = n ∧ c.carries.length = n) &&
    terminalsCheck g c.outputs c.sums c.carries &&
    c.adders.all (fun a => a.check g (2^n)) &&
    balanced (2^n) (wordTerms 1 c.sums ++ wordTerms 1 c.carries ++ scale (-1) spec ++
      c.adders.flatMap Adder.terms)

def ZeroCert.shape (c : ZeroCert) (g : Graph) (n : Nat) :=
  decide (c.sums.length = n ∧ c.carries.length = n) && terminalsCheck g c.outputs c.sums c.carries

def ZeroCert.equations (c : ZeroCert) (spec : Linear) :=
  wordTerms 1 c.sums ++ wordTerms 1 c.carries ++ scale (-1) spec ++ c.adders.flatMap Adder.terms

theorem ZeroCert.exact_zero_of {c : ZeroCert} {g : Graph} {n : Nat} {spec : Linear}
    (shape : c.shape g n = true) (ha : c.adders.all (fun a => a.check g (2^n)) = true)
    (p : Public) (u : Bits) (one : g.value p u 0 = true)
    (hl : total (g.value p u) (c.equations spec) ≡ 0 [ZMOD 2^n])
    {X : ℤ} (hspec : total (g.value p u) spec ≡ X + 2^n - 1 [ZMOD 2^n])
    (bound : |X| < 2^(n-1)) : c.outputs.all (g.value p u) = true ↔ X = 0 := by
  obtain ⟨⟨hs,hc⟩,ht⟩ := (by simpa only [ZeroCert.shape, Bool.and_eq_true, decide_eq_true_eq] using shape)
  let v := g.value p u
  have h := hl
  change total v (_ ++ _ ++ _ ++ _) ≡ 0 [ZMOD 2^n] at h
  have hz := adders_conserve p u one ha
  simp only [total_append, word_total, total_scale, one_mul, neg_one_mul] at h
  change total v _ ≡ 0 [ZMOD 2^n] at hz
  have h' := h.sub hz
  simp only [add_sub_cancel_right, sub_zero] at h'
  have h'' := h'.add_right (total v spec)
  simp only [add_assoc, neg_add_cancel, add_zero, zero_add] at h''
  have sums : (number v c.sums : ℤ) + number v c.carries ≡ X + 2^n - 1 [ZMOD 2^n] :=
    h''.trans hspec
  have h₁ := number_lt v c.sums
  have h₂ := number_lt v c.carries
  rw [hs] at h₁
  rw [hc] at h₂
  rw [terminals_iff p u one _ _ _ ht, hs]
  exact ⟨fun cols => zero_test h₁ h₂ (abs_lt.mp bound).1 (abs_lt.mp bound).2 cols sums,
    fun eqn => zero_test_complete h₁ h₂ eqn sums⟩

theorem ZeroCert.exact_zero {c : ZeroCert} {g : Graph} {n : Nat} {spec : Linear}
    (checked : c.check g n spec = true) (p : Public) (u : Bits) (one : g.value p u 0 = true)
    {X : ℤ} (hspec : total (g.value p u) spec ≡ X + 2^n - 1 [ZMOD 2^n])
    (bound : |X| < 2^(n-1)) : c.outputs.all (g.value p u) = true ↔ X = 0 := by
  obtain ⟨h,hb⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨hs,ha⟩ := Bool.and_eq_true_iff.mp h
  exact c.exact_zero_of hs ha p u one (balanced_eq _ one hb) hspec bound

end Gadget.Netlist
