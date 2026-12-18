module

public import Gadget.Netlist.Circuit
import Mathlib.Tactic.Ring

@[expose] public section

namespace Gadget.Netlist

/-- Symmetric difference of sorted tap lists. -/
def toggle (i : Nat) : Form → Form
  | [] => [i]
  | j :: js => if i = j then js else if i < j then i :: j :: js else j :: toggle i js

def xorF (a b : Form) : Form := a.foldr toggle b

private theorem parity_toggle (v : Bits) (i : Nat) (f : Form) :
    parity v (toggle i f) = (v i ^^ parity v f) := by
  induction f with
  | nil => simp [toggle, parity]
  | cons j js ih =>
    by_cases h : i = j
    · subst j; simp [toggle, parity]
    · by_cases lt : i < j
      · simp [toggle, h, lt, parity]
      · simp only [toggle, h, lt, ↓reduceIte, parity, List.foldr_cons]
        rw [show (toggle i js).foldr _ false = _ from ih]
        exact Bool.xor_left_comm ..

theorem parity_xor (v : Bits) (a b : Form) :
    parity v (xorF a b) = (parity v a ^^ parity v b) := by
  induction a with
  | nil => simp [xorF, parity]
  | cons i a ih =>
    change parity v (toggle i (xorF a b)) = ((v i ^^ parity v a) ^^ parity v b)
    rw [parity_toggle, ih, Bool.xor_assoc]

def Graph.computes (g : Graph) (out x y z : Form) : Bool :=
  (match out with
   | [i] => g.defines i ⟨x, y, z, none⟩
   | _ => false) ||
  (if x = [] ∨ y = [] then decide (out = z)
   else if x = [0] ∨ x = y then decide (out = xorF z y)
   else if y = [0] then decide (out = xorF z x)
   else false)

theorem Graph.computes_eq {g : Graph} {out x y z : Form} (p : Public) (u : Bits)
    (one : g.value p u 0 = true) (h : g.computes out x y z = true) :
    parity (g.value p u) out =
      (parity (g.value p u) z ^^ (parity (g.value p u) x && parity (g.value p u) y)) := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    next i => simpa [parity, Gate.eval] using g.value_gate h p u
    next => contradiction
  · split at h
    next he =>
      have := of_decide_eq_true h
      rcases he with he | he <;> simp [this, he, parity]
    next =>
      split at h
      next he =>
        rw [of_decide_eq_true h, parity_xor]
        rcases he with he | he <;> simp [he, parity, one]
      next =>
        split at h
        next he => rw [of_decide_eq_true h, parity_xor]; simp [he, parity, one]
        next => contradiction

def value (v : Bits) (f : Form) : ℤ := (parity v f).toNat

abbrev Linear := List (Form × ℤ)
def total (v : Bits) (l : Linear) : ℤ := (l.map fun (f,w) => w * value v f).sum

@[simp] theorem total_append (v : Bits) (a b : Linear) :
    total v (a ++ b) = total v a + total v b := by simp [total]

def scale (k : ℤ) (l : Linear) : Linear := l.map fun (f,w) => (f,k*w)

@[simp] theorem total_scale (v : Bits) (k : ℤ) (l : Linear) :
    total v (scale k l) = k * total v l := by
  induction l with
  | nil => simp [scale, total]
  | cons a l ih =>
    rcases a with ⟨f,w⟩
    change k*w*value v f + total v (scale k l) = k * (w*value v f + total v l)
    rw [ih]; ring

def number (v : Bits) : List Form → Nat
  | [] => 0
  | f :: fs => Nat.bit (parity v f) (number v fs)

theorem number_lt (v : Bits) (fs : List Form) : number v fs < 2^fs.length := by
  induction fs with
  | nil => exact Nat.zero_lt_one
  | cons f fs ih => exact Nat.bit_lt_two_pow_succ_iff.mpr ih

def wordTerms (w : ℤ) : List Form → Linear
  | [] => []
  | f :: fs => (f, w) :: wordTerms (2*w) fs

theorem word_total (v : Bits) (w : ℤ) (fs : List Form) :
    total v (wordTerms w fs) = w * number v fs := by
  induction fs generalizing w with
  | nil => simp [wordTerms, total, number]
  | cons f fs ih =>
    change w * value v f + total v (wordTerms (2*w) fs) = _
    rw [ih]
    cases h : parity v f <;> simp [number, Nat.bit, value, h] <;> ring

def inputForms (start : Nat) : Nat → List Form
  | 0 => []
  | n+1 => [start] :: inputForms (start+1) n

@[simp] theorem inputForms_length (s n : Nat) : (inputForms s n).length = n := by
  induction n generalizing s with | zero => rfl | succ n ih => simp [inputForms, ih]

def decode (u : Bits) (s n : Nat) : Word n :=
  ⟨number u (inputForms s n), by simpa using number_lt u (inputForms s n)⟩

theorem input_value {g : Graph} (p : Public) (u : Bits) {s n : Nat} (h : s+n ≤ g.inputs) :
    number (g.value p u) (inputForms s n) = (decode u s n).val := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change Nat.bit (parity _ [s]) (number _ _) = Nat.bit (parity _ [s]) (decode u (s+1) n).val
    rw [ih (by lia)]
    simp only [parity, List.foldr_cons, List.foldr_nil, Bool.xor_false]
    rw [Graph.value, ite_eq_left (by lia)]

/-- A column full adder. Empty inputs also encode half adders. -/
structure Adder where
  weight : ℤ
  x : Form
  y : Form
  z : Form
  sum : Form
  carry : Form

def Adder.check (a : Adder) (g : Graph) (m : ℤ) : Bool :=
  g.computes a.sum [] [] (xorF a.x (xorF a.y a.z)) &&
    (decide (2*a.weight % m = 0) ||
     g.computes a.carry (xorF a.x a.z) (xorF a.y a.z) a.z)

def Adder.terms (a : Adder) : Linear :=
  [(a.x, a.weight), (a.y, a.weight), (a.z, a.weight),
   (a.sum, -a.weight), (a.carry, -(2*a.weight))]

private theorem full_adder (x y z : Bool) :
    (x.toNat : ℤ) + y.toNat + z.toNat =
      (x ^^ (y ^^ z)).toNat + 2 * ((z ^^ ((x ^^ z) && (y ^^ z))).toNat : ℤ) := by
  let w (b : Bool) : Word 2 := ⟨b.toNat, by have := b.toNat_le; lia⟩
  let a := w x
  let b := w y
  let c := w z
  have step : CompressStep 2 [a,b,c] [sumRow a b c, carryRow a b c] :=
    .replace a b c (rest := []) .rfl .rfl
  have modEq := compress_preserves_mod (Relation.ReflTransGen.single step)
  have input : rowSum [a,b,c] = (x.toNat : ℤ) + y.toNat + z.toNat := by
    simp [rowSum, a, b, c, w, add_assoc]
  have output : rowSum [sumRow a b c, carryRow a b c] =
      (x ^^ (y ^^ z)).toNat + 2 * ((z ^^ ((x ^^ z) && (y ^^ z))).toNat : ℤ) := by
    simp only [rowSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      sumRow, carryRow, a, b, c, w]
    cases x <;> cases y <;> cases z <;> decide
  rw [input, output] at modEq
  unfold Int.ModEq at modEq
  have := x.toNat_le
  have := y.toNat_le
  have := z.toNat_le
  have := (x ^^ (y ^^ z)).toNat_le
  have := (z ^^ ((x ^^ z) && (y ^^ z))).toNat_le
  lia

theorem Adder.conserves {a : Adder} {g : Graph} {m : ℤ} (p : Public) (u : Bits)
    (one : g.value p u 0 = true) (h : a.check g m = true) :
    total (g.value p u) a.terms ≡ 0 [ZMOD m] := by
  let v := g.value p u
  obtain ⟨hs, hc⟩ := Bool.and_eq_true_iff.mp h
  have hs' := g.computes_eq p u one hs
  change parity v a.sum = (parity v (xorF a.x (xorF a.y a.z)) ^^ (false && false)) at hs'
  simp only [parity_xor, Bool.false_and, Bool.xor_false] at hs'
  have hf := full_adder (parity v a.x) (parity v a.y) (parity v a.z)
  let c := parity v a.z ^^ ((parity v a.x ^^ parity v a.z) && (parity v a.y ^^ parity v a.z))
  have eqn : total v a.terms = 2*a.weight * ((c.toNat : ℤ) - value v a.carry) := by
    simp only [total, Adder.terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    unfold value
    change parity v a.sum = _ at hs'
    rw [hs']
    change _ = _ + 2 * (c.toNat : ℤ) at hf
    calc
      _ = a.weight * (((parity v a.x).toNat : ℤ) + (parity v a.y).toNat + (parity v a.z).toNat - (parity v a.sum).toNat) - 2*a.weight*(parity v a.carry).toNat := by rw [hs']; ring
      _ = _ := by rw [hf, hs']; ring
  rw [eqn]
  rcases Bool.or_eq_true_iff.mp hc with htop | hc
  · have hm : 2*a.weight ≡ 0 [ZMOD m] := by simpa [Int.ModEq] using of_decide_eq_true htop
    simpa using hm.mul_right ((c.toNat : ℤ) - value v a.carry)
  · have hc' := g.computes_eq p u one hc
    rw [parity_xor, parity_xor] at hc'
    change parity v a.carry = c at hc'
    simp [value, hc']

theorem adders_conserve {as : List Adder} {g : Graph} {m : ℤ} (p : Public) (u : Bits)
    (one : g.value p u 0 = true) (h : as.all (fun a => a.check g m) = true) :
    total (g.value p u) (as.flatMap Adder.terms) ≡ 0 [ZMOD m] := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    obtain ⟨ha, ht⟩ := Bool.and_eq_true_iff.mp h
    simpa using (a.conserves p u one ha).add (ih ht)

end Gadget.Netlist
