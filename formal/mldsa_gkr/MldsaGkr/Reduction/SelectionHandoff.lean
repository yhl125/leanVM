module

public import MldsaGkr.Reduction.TerminalDraw
public import MldsaGkr.Bridge.Gadget.Selection
public import Mathlib.Algebra.CharP.Defs
import all MldsaGkr.Reduction.TerminalDraw
import all MldsaGkr.Bridge.Gadget.Selection

public section
namespace MldsaGkr.Reduction.SelectionHandoff

open Finset TerminalDraw
open MldsaGkr.Bridge.Gadget
open _root_.Gadget.Netlist.Butterfly

noncomputable section
set_option maxRecDepth 10000
variable {E : Type*} [Field E]

abbrev Slot := Fin 1024
abbrev Output := Fin 234
abbrev Pred := Fin 227
abbrev Point (E : Type*) := Fin 10 → E

def eqSlot (u : Point E) (s : Slot) : E := weight u ((address 10).symm s)

def extend (u : Point E) (v : Slot → E) : E := ∑ s, eqSlot u s * v s

private theorem eq_total (u : Point E) : ∑ s, eqSlot u s = 1 := by
  exact ((address 10).symm.sum_comp (weight u)).trans (sum_weight u)

def binIndex (s : Slot) : Fin 256 := ⟨orderIndex s, (order_bound s).trans (by decide)⟩

def bins (u : Point E) (i : Fin 256) : E :=
  ∑ s, if binIndex s = i then eqSlot u s else 0

/-- The 16 subset sums for four consecutive bins. Little-endian within each word. -/
def subset (x : Fin 4 → E) (n : ℕ) : E := ∑ b, if n.testBit b.val then x b else 0

def nibble (mask : ℕ) (g : Fin 64) : ℕ :=
  let word := (mask >>> (64 * (g.val / 16))) % 2^64
  (word >>> (4 * (g.val % 16))) % 2^4

private theorem nibble_bit (mask : ℕ) (g : Fin 64) (b : Fin 4) :
    (nibble mask g).testBit b.val = mask.testBit (finProdFinEquiv (g, b)).val := by
  have h : 4 * (g.val % 16) + b.val < 64 := by lia
  simp only [nibble, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    b.isLt, h, decide_true, Bool.true_and]
  congr 1
  change _ = b.val + 4 * g.val
  lia

def maskSum (u : Point E) (mask : ℕ) : E :=
  ∑ g, subset (fun b => bins u (finProdFinEquiv (g, b))) (nibble mask g)

private theorem maskSum_eq (u : Point E) (mask : ℕ) :
    maskSum u mask = ∑ s, if mask.testBit (orderIndex s) then eqSlot u s else 0 := by
  let f (i : Fin 256) := if mask.testBit i.val then bins u i else 0
  calc
    maskSum u mask = ∑ p : Fin 64 × Fin 4, f (finProdFinEquiv p) := by
      simp only [maskSum, subset, nibble_bit, Fintype.sum_prod_type, f]
    _ = ∑ i, f i := (finProdFinEquiv (m := 64) (n := 4)).sum_comp f
    _ = _ := by
      simp only [f, bins, ite_sum_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      rw [sum_eq_single (binIndex s)]
      · simp [binIndex]
      · intro i _ hi
        simp [Ne.symm hi]
      · simp

def relayMask : ℕ := 2^255 - 1

private theorem relay_bit (s : Slot) : relayMask.testBit (orderIndex s) = true := by
  rw [relayMask, Nat.testBit_two_pow_sub_one, decide_eq_true (order_bound s)]

/-- The selection layer marks every fixed occurrence with the all-255-bits mask. -/
def tapWeight (u : Point E) (mask : ℕ) : E :=
  if mask = relayMask then 1 else maskSum u mask

private theorem tapWeight_eq (u : Point E) (mask : ℕ) :
    tapWeight u mask = ∑ s, if mask.testBit (orderIndex s) then eqSlot u s else 0 := by
  by_cases h : mask = relayMask
  · subst mask
    simp [tapWeight, relay_bit, eq_total]
  · simp [tapWeight, h, maskSum_eq]

/-- Boolean coefficient of the strict forward form, retaining the parity of repeated taps. -/
def coefficient (s : Slot) (j : Output) (m : Pred) : ℕ :=
  (((binForms (orderIndex s))[j.val]?.getD []).count m.val) % 2

def slotWeights (a : Output → E) (m : Pred) (s : Slot) : E :=
  ∑ j, a j * (coefficient s j m : E)

def rowTaps (j : Output) := Masks.rows[j.val]?.getD []

def scatter (u : Point E) (m : Pred) (row : List (ℕ × ℕ)) : E :=
  (row.map fun t => if t.1 = m.val then tapWeight u t.2 else 0).sum

def publicWeights (a : Output → E) (u : Point E) (m : Pred) : E :=
  ∑ j, a j * scatter u m (rowTaps j)

private def active (i : ℕ) (row : List (ℕ × ℕ)) :=
  (row.filter fun t => t.2.testBit i).map Prod.fst

private theorem active_row (s : Slot) (j : Output) :
    active (orderIndex s) (rowTaps j) = (binForms (orderIndex s))[j.val]?.getD [] := by
  rw [← masks_checked ⟨orderIndex s, order_bound s⟩]
  simp only [maskedForms, List.getElem?_map, rowTaps]
  cases Masks.rows[j.val]? <;> rfl

private theorem scatter_eq (u : Point E) (m : Pred) (row : List (ℕ × ℕ)) :
    scatter u m row = extend u (fun s => ((active (orderIndex s) row).count m.val : E)) := by
  induction row with
  | nil => simp [scatter, extend, active]
  | cons t row ih =>
    have step (s : Slot) :
        ((active (orderIndex s) (t :: row)).count m.val : E) =
        (if t.1 = m.val ∧ t.2.testBit (orderIndex s) then 1 else 0) +
        ((active (orderIndex s) row).count m.val : E) := by
      by_cases he : t.1 = m.val <;> cases hb : t.2.testBit (orderIndex s) <;>
        simp [active, he, hb, add_comm]
    simp only [scatter, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [extend, step, mul_add, sum_add_distrib]
    apply congrArg (· + _)
    by_cases he : t.1 = m.val <;> simp [he, tapWeight_eq, mul_ite]

theorem public_predecessor_weights [CharP E 2] (a : Output → E) (u : Point E) (m : Pred) :
    publicWeights a u m = extend u (slotWeights a m) := by
  simp only [publicWeights, scatter_eq, active_row, extend, slotWeights, coefficient,
    ← CharP.cast_eq_mod E 2, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

/-- Physical pack segments in increasing bit order: signature high, slot, member. -/
structure Pack (E : Type*) (h k : ℕ) where
  sigHigh : Fin h → E
  slot : Point E
  member : Fin k → E

abbrev Rows (h k : ℕ) := Bits k → Slot → Bits h → Fin 16 → Pred → Bool

variable {h k : ℕ}

def lanes (B : Rows h k) (μ : Fin 16 → E) (m : Pred) (t : Bits k) (s : Slot) (g : Bits h) : E :=
  ∑ i, if B t s g i m then μ i else 0

def contract (B : Rows h k) (μ : Fin 16 → E) (p : Pack E h k) (m : Pred) (s : Slot) : E :=
  ∑ t, ∑ g, (weight p.member t * weight p.sigHigh g) * lanes B μ m t s g

/-- Equality weight of one physical pack. Signature-high bits are least significant. -/
def packWeight (p : Pack E h k) (t : Bits k) (s : Slot) (g : Bits h) : E :=
  weight (Fin.append p.sigHigh (Fin.append p.slot p.member))
    (Fin.append g (Fin.append ((address 10).symm s) t))

private theorem packWeight_eq (p : Pack E h k) (t : Bits k) (s : Slot) (g : Bits h) :
    packWeight p t s g = weight p.member t * eqSlot p.slot s * weight p.sigHigh g := by
  unfold packWeight eqSlot weight
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.prod_univ_add (a := 10) (b := k)]
  simp only [Fin.append_left, Fin.append_right]
  ac_rfl

/-- Evaluate the handed-off claim directly against the bits of each physical pack. -/
def evaluate (B : Rows h k) (w : Pred → E) (μ : Fin 16 → E) (p : Pack E h k) : E :=
  ∑ m, w m * ∑ t, ∑ s, ∑ g,
    packWeight p t s g * lanes B μ m t s g

def terminal (a : Output → E) (B : Rows h k) (μ : Fin 16 → E) (p : Pack E h k) (u : Point E) : E :=
  ∑ m, extend u (slotWeights a m) * extend u (contract B μ p m)

theorem handoff_evaluation [CharP E 2] (a : Output → E) (B : Rows h k) (μ : Fin 16 → E)
    (p : Pack E h k) (u : Point E) :
    evaluate B (publicWeights a u) μ {p with slot := u} = terminal a B μ p u := by
  simp only [evaluate, terminal, public_predecessor_weights, packWeight_eq]
  apply sum_congr rfl
  intro m _
  congr 1
  unfold extend contract
  simp only [mul_sum]
  rw [sum_comm (f := fun t s => ∑ g, _)]
  simp only [mul_left_comm, mul_comm]

end
end MldsaGkr.Reduction.SelectionHandoff
