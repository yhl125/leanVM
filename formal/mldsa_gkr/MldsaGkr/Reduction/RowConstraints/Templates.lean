import MldsaGkr.Bridge.ConstraintWiring.Rows
import MldsaGkr.Reduction.FixedProjection.Rmfe

namespace MldsaGkr.Reduction.RowConstraints
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Rows
open MldsaGkr.Reduction.FixedProjection
open Finset

/-- Symbolic execution follows the committed output at each allocated AND. -/
inductive Wire
  | zero | col (i : ℕ) | pub (i : ℕ)
  | xor (a b : Wire) | prod (a b : Wire) | flip (a : Wire)
  deriving Inhabited

instance : XorOp Wire := ⟨Wire.xor⟩
instance : AndOp Wire := ⟨Wire.prod⟩
instance : Complement Wire := ⟨Wire.flip⟩

def Wire.bit (c u : ℕ → Bool) : Wire → Bool
  | .zero => false | .col i => c i | .pub i => u i
  | .xor a b => a.bit c u ^^ b.bit c u
  | .prod a b => a.bit c u && b.bit c u
  | .flip a => !(a.bit c u)

def Wire.inRange (t : Table) : Wire → Bool
  | .col i => i < t.primary+t.gates
  | .pub i => (t == .sb || t == .hd) && decide (i < 9)
  | .zero => true
  | .xor a b | .prod a b => a.inRange t && b.inRange t
  | .flip a => a.inRange t

theorem Wire.read_columns (w : Wire) (t : Table) (hw : w.inRange t = true)
    (c d u : ℕ → Bool) (h : ∀ k, k < t.primary+t.gates → c k = d k) :
    w.bit c u = w.bit d u := by
  induction w with
  | col k => exact h k (of_decide_eq_true hw)
  | zero | pub _ => rfl
  | xor a b ha hb | prod a b ha hb =>
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp hw
    simp only [bit, ha x, hb y]
  | flip a ha => simp only [bit, ha hw]

def entries (t : Table) : List Wire :=
  let aux := wires Wire.col t.primary t.gates
  (((template t Wire.col Wire.pub).residuals aux).getD ([], [])).1

def ports (t : Table) := ((template t Wire.col Wire.pub).read Wire.col t.primary).2

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem pointwise_checks (q : Circuit Bool) (bs : List Bool) :
    Pointwise q bs ↔ ∃ zs, (q.residuals bs).map Prod.fst = some zs ∧ ∀ b ∈ zs, b = false := by
  induction q generalizing bs with
  | ret a =>
    obtain ⟨zs,ps⟩ := a
    cases bs <;> simp [Pointwise, Circuit.residuals, Program.inspect]
  | gate l r k ih =>
    cases bs with
    | nil => simp [Pointwise, Circuit.residuals, Program.inspect]
    | cons b bs =>
      rw [Pointwise, ih]
      cases h : (k b).inspect bs with
      | none => simp [Circuit.residuals, Program.inspect, h]
      | some v =>
        obtain ⟨gs,zs,ps⟩ := v
        simp [Circuit.residuals, Program.inspect, h, List.cons_append]
        intros
        cases b <;> cases l <;> cases r <;> decide

/-- Normalize affine XORs exactly as Appendix A does. Column and public indices
are disjoint. A product of two nonconstant operands retains both factors. -/
inductive Form
  | affine (constant : Bool) (inputs : Finset (ℕ ⊕ ℕ))
  | plus (a b : Form) | times (a b : Form)
  deriving Inhabited

def Form.add : Form → Form → Form
  | .affine c s, .affine d t => .affine (c ^^ d) ((s \ t) ∪ (t \ s))
  | a, b => .plus a b

def Form.scale (c : Bool) (a : Form) : Form := if c then a else .affine false ∅

def Form.mul (a b : Form) : Form :=
  match a,b with
  | .affine c s, .affine d t =>
    if s = ∅ then b.scale c else if t = ∅ then a.scale d else .times a b
  | _, _ => .times a b

def Wire.form : Wire → Form
  | .zero => .affine false ∅
  | .col i => .affine false {.inl i}
  | .pub i => .affine false {.inr i}
  | .xor a b => a.form.add b.form
  | .prod a b => a.form.mul b.form
  | .flip a => (.affine true ∅ : Form).add a.form

def Form.value {R : Type*} [CommRing R] (f : ℕ ⊕ ℕ → R) : Form → R
  | .affine c s => (if c then 1 else 0) + ∑ i ∈ s, f i
  | .plus a b => a.value f + b.value f
  | .times a b => a.value f * b.value f

theorem Form.value_add {R : Type*} [CommRing R] [CharP R 2] (f : ℕ ⊕ ℕ → R) (a b : Form) :
    (a.add b).value f = a.value f + b.value f := by
  cases a <;> cases b <;> try rfl
  rename_i c s d t
  have hs := sum_union (f := f) (disjoint_sdiff_inter s t)
  have ht := sum_union (f := f) (disjoint_sdiff_inter t s)
  rw [sdiff_union_inter] at hs ht
  rw [inter_comm t s] at ht
  have dis : Disjoint (s \ t) (t \ s) := disjoint_left.mpr fun _ h k =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  simp only [Form.add, Form.value, sum_union dis, hs, ht]
  have cancel (x y : R) : x + (x + y) = y := by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  cases c <;> cases d <;> simp [add_assoc, add_left_comm, add_comm, cancel]

theorem Form.value_mul {R : Type*} [CommRing R] (f : ℕ ⊕ ℕ → R) (a b : Form) :
    (a.mul b).value f = a.value f * b.value f := by
  cases a <;> cases b <;> try rfl
  rename_i c s d t
  simp only [Form.mul]
  split_ifs with h k <;> subst_vars <;> cases c <;> cases d <;> simp [Form.scale, Form.value]

theorem Wire.value_bit {E : Type*} [Field E] [CharP E 2] (w : Wire) (c u : ℕ → Bool) :
    w.form.value (fun i => (bitE (Sum.elim c u i) : E)) = bitE (w.bit c u) := by
  induction w with
  | zero => simp [form, bit, Form.value]
  | col i | pub i => simp [form, bit, Form.value]
  | xor a b ia ib => simp [form, bit, Form.value_add, ia, ib, bitE_xor]
  | prod a b ia ib => simp [form, bit, Form.value_mul, ia, ib, bitE_and]
  | flip a ih =>
    simp only [form, bit, Form.value_add, Form.value, ih]
    cases a.bit c u <;> simp [CharTwo.add_self_eq_zero]

def Form.bound : Form → ℕ
  | .affine _ s => if s = ∅ then 0 else 1
  | .plus a b => max a.bound b.bound
  | .times a b => a.bound + b.bound

def tables : List Table := [.rd,.zd,.xa,.sc,.sj,.sb,.hd,.he,.ah]
def sources : List Table := [.xa,.sc,.hd,.ah,.sj,.rd]
def rowCount := (tables.map (fun t => (entries t).length)).sum
def termCount := rowCount + sources.length

theorem census : tables.map (fun t => (entries t).length) = [167,102,33,27,0,13,74,35,0] := by
  rfl

theorem entry_in_range (t : Table) (w : Wire) (hw : w ∈ entries t) : w.inRange t = true := by
  have ok : (entries t).all (Wire.inRange t) = true := by cases t <;> decide +kernel
  exact List.all_eq_true.mp ok w hw

theorem quadratic (t : Table) (w : Wire) (hw : w ∈ entries t) : w.form.bound ≤ 2 := by
  have ok : (entries t).all (fun x => decide (x.form.bound ≤ 2)) = true := by
    cases t <;> decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp ok) w hw)

end MldsaGkr.Reduction.RowConstraints
