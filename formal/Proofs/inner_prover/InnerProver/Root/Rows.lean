import InnerProver.Root.Views
import MldsaGkr.Reduction.RowConstraints.Boolean
import MldsaGkr.Reduction.LinearConsistency.Pins

namespace MldsaGkr.Prover.PackedEq
open Bridge Bridge.Records Bridge.ConstraintWiring
open Reduction.RowConstraints Reduction.LinearConsistency LeanVM.Parameters

variable {p : Nat} {g a : Stack (2^p)} (h : PackedEq g a) (i : Fin (2^p))
include h

theorem cubes (t : Table) (ha : CubeRows a i t) : CubeRows g i t := by
  intro x hx sel
  have ht : 0 < t.height := by cases t <;> decide
  rw [rowAt_iff]
  intro w hw
  rw [w.read_columns t (entry_in_range _ _ hw) _ (rowCol a i t (x % t.height)) _ (by
    intro c hc
    rw [rowCol_eq _ _ _ _ _ hc, rowCol_eq _ _ _ _ _ hc]
    exact h.column_eq i t _ _ (Nat.mod_lt _ ht) hc)]
  exact (rowAt_iff ..).mp (ha x hx sel) w hw

-- The four derived ports use the same bounded symbolic wires as the row equations.
set_option maxRecDepth 65536 in
private theorem port_eq (k : Derived) (r b : Nat) (hr : r < k.table.height) (hb : b < k.width) :
    linearRead (E := E) g i (.portBit k.table r k.key b) =
    linearRead (E := E) a i (.portBit k.table r k.key b) := by
  have cert : (List.range k.width).all (fun j => (portAt k.table k.key j).inRange k.table) = true := by
    cases k <;> decide +kernel
  have bound := List.all_eq_true.mp cert b (List.mem_range.mpr hb)
  rw [linearRead, linearRead, Wire.value_bit, Wire.value_bit]
  exact congrArg _ (Wire.read_columns _ _ bound _ _ _ (h.column_eq i _ r · hr))

set_option maxHeartbeats 800000 in
theorem pin_eq (f : Family) (r b : Nat) (live : f.active r b) :
    linearRead (E := E) g i (f.pins r b).1 = linearRead a i (f.pins r b).1 ∧
    linearRead (E := E) g i (f.pins r b).2 = linearRead a i (f.pins r b).2 := by
  have bit (x : Nat) (hx : x < 2753663) :
      linearRead (E := E) g i (.bit x) = linearRead a i (.bit x) :=
    congrArg Reduction.FixedProjection.bitE (h.plane_eq i x hx)
  have rd := h.port_eq i .digit
  have xa := h.port_eq i .xaNext
  have sc := h.port_eq i .scNext
  have sb := h.port_eq i .sbNext
  simp only [Derived.table, Derived.key, Derived.width, Table.height] at rd xa sc sb
  cases f <;> simp only [Family.active] at live <;>
    simp only [Family.pins, columnOffset, Table.base, Table.height, iw, term] <;>
    (try split_ifs) <;> simp (disch := omega) only [bit, rd, xa, sc, sb, linearRead.eq_1,
      and_self]

theorem pins (f : Family) (ha : Equations a i f) : Equations g i f := by
  rw [← family_linear_iff (E := E)] at ha ⊢
  intro j
  specialize ha j
  simp only [Reduction.LinearConsistency.residual, taps, nativePair_eq] at ha ⊢
  split_ifs at ha ⊢ with live
  · obtain ⟨l,r⟩ := h.pin_eq i f _ _ ((emitted_iff ..).mp live)
    exact (congrArg₂ (· + ·) l r).trans ha
  · rfl

end MldsaGkr.Prover.PackedEq
