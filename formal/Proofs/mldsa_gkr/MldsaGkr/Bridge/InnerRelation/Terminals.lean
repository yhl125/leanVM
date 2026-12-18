import MldsaGkr.Bridge.PhysicalGadgets
import MldsaGkr.Bridge.Gadget.Selection

namespace MldsaGkr.Bridge.InnerRelation
open Records
open _root_.Gadget.Netlist

/-- EightButterflies, FourButterflies, SingleButterfly in native family order. Pointwise has four rows of 256 frequencies. -/
def members (f : Fin 3) : Nat := if f = 0 then 8 else if f = 1 then 4 else 1

/-- The native start claim zero-extends the ordered final layer to its power-of-two width. -/
def Prescribed (live width : Nat) (xs : List Bool) : Prop :=
  ∀ c : Fin width, (xs[c.val]?).getD false = decide (c.val < live)

variable {P : Nat} (g : Stack P)

/-- Position is the low coordinate, then ordinal/stage, then family-local member.
    Columns are in the strict export's terminal order, including the implicit zero tail. -/
def BFTables : Prop :=
  ∀ (f : Fin 3) (t : Fin (members f)) (θ : Fin 1024) (i : Fin P),
    Prescribed 74 128 (Gadget.maskedEval θ
      (PhysicalGadgets.bfRows g (f, i.val + P*(θ.val + 1024*t.val))))

def PWTable : Prop :=
  ∀ (a : Fin 1024) (i : Fin P), Prescribed 51 64
    (Pointwise.eval (PhysicalGadgets.pwRows g (i.val + P*a.val)))

private theorem live_all {live width : Nat} {xs : List Bool} (h : Prescribed live width xs)
    (len : xs.length = live) (bound : live ≤ width) : xs.all id = true := by
  rw [List.all_eq_true, List.forall_mem_iff_getElem]
  intro c hc
  have lt : c < live := len ▸ hc
  simpa only [getElem?_pos xs c hc, Option.getD_some, decide_eq_true lt, id_eq] using
    h ⟨c, lt_of_lt_of_le lt bound⟩

private theorem member_bound (m : Fin 13) :
    (Gadget.familyMember m).2 < members (Gadget.familyMember m).1 := by revert m; decide

theorem bf_live (h : BFTables g) (i : Fin P) (m s j) :
    (Butterfly.eval false (Gadget.slot s j)
      (PhysicalGadgets.bfRows g (Gadget.bfInstance i m s j))).all id = true := by
  let fm := Gadget.familyMember m
  have row := h fm.1 ⟨fm.2, member_bound m⟩ (Gadget.slot s j) i
  rw [Gadget.masked_terminals] at row
  apply live_all row _ (by decide)
  unfold Butterfly.eval _root_.Gadget.Netlist.Circuit.eval
  rw [List.length_map]
  rfl

theorem pw_live (h : PWTable g) (i : Fin P) (r f) :
    (Pointwise.eval (PhysicalGadgets.pwRows g (Gadget.pwInstance i r f))).all id = true := by
  apply live_all (h (MldsaGkr.Lattice.rowAddr r f) i) _ (by decide)
  unfold Pointwise.eval _root_.Gadget.Netlist.Circuit.eval
  rw [List.length_map]
  rfl

end MldsaGkr.Bridge.InnerRelation
