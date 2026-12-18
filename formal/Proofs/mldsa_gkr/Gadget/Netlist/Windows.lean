module

public import Gadget.Netlist.Packed
import Mathlib.Tactic.Ring

@[expose] public section
namespace Gadget.Netlist

def basisAt (w d : Nat) : List Bool :=
  (List.range (2^w-1)).map fun j => decide (((j+1) &&& d) = j+1)

def tableCheck (z w : Nat) (cs : List Nat) : Bool :=
  (List.range (2^w)).all fun d => selectedWord cs (basisAt w d) = z*d

structure Twiddle where
  z : Fin q
  small : List Nat
  large : List Nat
  small_ok : tableCheck z.val 3 small = true
  large_ok : tableCheck z.val 5 large = true

def Twiddle.public (t : Twiddle) : Public := fun w => if w = 3 then t.small else t.large

theorem Twiddle.multiple (t : Twiddle) {w d : Nat} (hw : w = 3 ∨ w = 5) (hd : d < 2^w) :
    selectedWord (t.public w) (basisAt w d) = t.z.val*d := by
  rcases hw with rfl | rfl
  · exact of_decide_eq_true (List.all_eq_true.mp t.small_ok d (List.mem_range.mpr hd))
  · exact of_decide_eq_true (List.all_eq_true.mp t.large_ok d (List.mem_range.mpr hd))

/-- A product tree for one exported nonempty window monomial. -/
inductive Mono
  | bit (offset : Nat)
  | prod (name : Nat) (lo hi : Mono)

def Mono.wire (s : Nat) : Mono → Nat
  | .bit b => s+b
  | .prod i _ _ => i

def Mono.atDigit (d : Nat) : Mono → Bool
  | .bit b => d.testBit b
  | .prod _ l h => l.atDigit d && h.atDigit d

def Mono.check (g : Graph) (s w : Nat) : Mono → Bool
  | .bit b => decide (b < w)
  | .prod i l h => l.check g s w && h.check g s w &&
      g.defines i ⟨[l.wire s], [h.wire s], [], none⟩

theorem form_at (s w i : Nat) (hi : i < w) :
    (inputForms s w)[i]?.getD [] = [s+i] := by
  induction w generalizing s i with
  | zero => lia
  | succ w ih =>
    cases i with
    | zero => simp [inputForms]
    | succ i =>
      simpa [inputForms, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (s+1) i (by lia)

theorem Mono.correct {g : Graph} (p : Public) (u : Bits) {s w : Nat} (m : Mono)
    (h : m.check g s w = true) :
    g.value p u (m.wire s) = m.atDigit (number (g.value p u) (inputForms s w)) := by
  induction m with
  | bit b => simp [Mono.wire, Mono.atDigit, bit_number, form_at s w b (of_decide_eq_true h), parity]
  | prod i l r ihl ihr =>
    obtain ⟨⟨hl,hr⟩, hg⟩ := (by simpa only [Mono.check, Bool.and_eq_true] using h)
    change g.value p u i = _
    rw [g.value_gate hg p u]
    simp only [Gate.eval, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, Bool.false_xor, ihl hl, ihr hr, Mono.atDigit]

structure Window where
  start : Nat
  width : Nat
  basis : List Mono
  outputs : List Nat

def singles (xs : List Nat) : List Form := xs.map fun i => [i]

def Window.check (c : Window) (g : Graph) : Bool :=
  decide ((c.width = 3 ∨ c.width = 5) ∧ c.outputs.length = 23+c.width) &&
  c.basis.all (Mono.check g c.start c.width) &&
  (List.range (2^c.width)).all (fun d => decide (c.basis.map (Mono.atDigit d) = basisAt c.width d)) &&
  (List.range c.outputs.length).all (fun i => g.defines (c.outputs[i]?.getD 0)
     ⟨[], [], c.basis.map (Mono.wire c.start), some (c.width, i)⟩)

theorem Window.correct {g : Graph} (t : Twiddle) (u : Bits) {c : Window} (h : c.check g = true) :
    number (g.value t.public u) (singles c.outputs) =
      t.z.val * number (g.value t.public u) (inputForms c.start c.width) := by
  simp only [Window.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hw,ho⟩, hm⟩, hb⟩, hg⟩ := h
  let v := g.value t.public u
  let d := number v (inputForms c.start c.width)
  have hd : d < 2^c.width := by simpa [d] using number_lt v (inputForms c.start c.width)
  have hz : t.z.val < 2^23 := t.z.isLt.trans (by decide)
  have hzd : t.z.val*d < 2^c.outputs.length := by
    rw [ho, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hz hd
  have hb' : (c.basis.map (fun m => v (m.wire c.start))) = basisAt c.width d := by
    calc
      _ = c.basis.map (Mono.atDigit d) := List.map_congr_left (fun m hi => m.correct _ _
        (List.all_eq_true.mp hm m hi))
      _ = _ := of_decide_eq_true (List.all_eq_true.mp hb d (List.mem_range.mpr hd))
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < c.outputs.length
  · have hj := g.value_gate (List.all_eq_true.mp hg i (List.mem_range.mpr hi)) t.public u
    simp only [Gate.eval, parity, List.foldr_nil, Bool.false_and, Bool.xor_false, List.map_map] at hj
    change v _ = (selectedWord _ (c.basis.map (fun m => v (m.wire c.start)))).testBit i at hj
    rw [hb', t.multiple hw hd] at hj
    simpa [bit_number, singles, hi, parity, v, d] using hj
  · have h₁ := number_lt v (singles c.outputs)
    have h₂ : c.outputs.length ≤ i := by lia
    have hp := Nat.pow_le_pow_right (n := 2) (by decide) h₂
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa [singles] using h₁) hp),
      Nat.testBit_lt_two_pow (hzd.trans_le hp)]

theorem number_append (v : Bits) (xs ys : List Form) :
    number v (xs ++ ys) = number v xs + 2^xs.length * number v ys := by
  induction xs with
  | nil => simp [number]
  | cons x xs ih =>
    simp only [List.cons_append, number, ih, List.length_cons, pow_succ]
    cases parity v x <;> simp [Nat.bit] <;> ring

def windowTerms : List Window → Linear
  | [] => []
  | w::ws => wordTerms 1 (singles w.outputs) ++ scale (2^w.width) (windowTerms ws)

theorem windows_total {g : Graph} (t : Twiddle) (u : Bits) (ws : List Window)
    (h : ws.all (fun w => w.check g) = true) :
    total (g.value t.public u) (windowTerms ws) =
      (t.z.val : ℤ) * number (g.value t.public u) (ws.flatMap fun w => inputForms w.start w.width) := by
  induction ws with
  | nil => simp [windowTerms, number, total]
  | cons w ws ih =>
    obtain ⟨hw, ht⟩ := Bool.and_eq_true_iff.mp h
    rw [windowTerms, total_append, word_total, w.correct t u hw, total_scale, ih ht,
      List.flatMap_cons, number_append, inputForms_length, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    ring

end Gadget.Netlist
