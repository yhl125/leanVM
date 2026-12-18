import MldsaGkr.Reduction.GadgetLayer.Netlist
import MldsaGkr.Reduction.GadgetLayer.Terminal

namespace MldsaGkr.Reduction.GadgetLayer
open TerminalDraw FixedProjection MldsaGkr.Bridge
open MldsaGkr.Bridge.Records (Stack)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [Field E]

def memberBits : Family → ℕ | .eightButterflies => 3 | .fourButterflies => 2 | _ => 0
def inputWidth : Family → ℕ | .pw => 280 | _ => 119
def bfIndex : Family → Fin 3 | .fourButterflies => 1 | .oneButterfly => 2 | _ => 0

def net (f : Family) : Circuit (inputWidth f) f.live :=
  match f with | .pw => pwCircuit | .eightButterflies | .fourButterflies | .oneButterfly => bfCircuit

def positionIndex (h : ℕ) : Lane × Bits h ≃ Fin (2^(4+h)) :=
  ((Equiv.prodCongr (address 4).symm (Equiv.refl _)).trans (Fin.appendEquiv 4 h)).trans (address _)

private theorem append_address {m n} (lo : Bits m) (hi : Bits n) :
    (address _ (Fin.append lo hi)).val = (address m lo).val + 2^m * (address n hi).val := by
  simp only [address_val, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd,
    Fin.val_natAdd, pow_add, Finset.mul_sum, mul_ite, mul_zero]

def inputRow {h} (g : Stack (2^(4+h))) (f : Family) (mem : Bits (memberBits f))
    (s : SelectionHandoff.Slot) (i : Fin (2^(4+h))) : _root_.Gadget.Netlist.Bits :=
  match f with
  | .pw => PhysicalGadgets.pwRows g (i.val + 2^(4+h)*s.val)
  | .eightButterflies | .fourButterflies | .oneButterfly => PhysicalGadgets.bfRows g
      (bfIndex f, i.val + 2^(4+h)*(s.val + 1024*(address _ mem).val))

def inputs {h} (g : Stack (2^(4+h))) (f : Family) :
    Predecessor (High h (memberBits f)) (inputWidth f) := fun pack lane j =>
  let z := (packedIndex h (memberBits f)).symm pack
  inputRow g f z.1 z.2.1 (positionIndex h (lane,z.2.2)) j.val

private theorem input_bits {h} (g : Stack (2^(4+h))) (f : Family)
    (mem : Bits (memberBits f)) (s : SelectionHandoff.Slot) (sig : Bits h) (lane : Lane) :
    Circuit.input.bits (inputs g f) (packedIndex h _ (mem,s,sig)) lane =
      inputRow g f mem s (positionIndex h (lane,sig)) := by
  funext j
  unfold Circuit.bits
  simp only [Circuit.eval, readRow, inputs, Equiv.symm_apply_apply]
  split
  · rfl
  · rename_i hj
    cases f <;> simp only [inputWidth] at hj <;>
      simp (disch := lia) only [inputRow, PhysicalGadgets.bfRows, PhysicalGadgets.pwRows,
        PhysicalGadgets.at_live, PhysicalGadgets.bfInput, PhysicalGadgets.pwInput, ite_eq_right]

def terminals (f : Family) (s : SelectionHandoff.Slot) (b : _root_.Gadget.Netlist.Bits) :=
  match f with
  | .pw => _root_.Gadget.Netlist.Pointwise.eval b
  | _ => Gadget.maskedEval s b

theorem terminals_eq {h} (g : Stack (2^(4+h))) (f : Family) (mem : Bits (memberBits f))
    (s : SelectionHandoff.Slot) (sig : Bits h) (lane : Lane) :
    terminals f s (inputRow g f mem s (positionIndex h (lane,sig))) =
      (List.range f.live).map ((net f).bits (inputs g f) (packedIndex h _ (mem,s,sig)) lane) := by
  rw [← input_bits]
  cases f <;> simp only [terminals, Gadget.masked_terminals, net, Family.live]
  · simpa only [Equiv.symm_apply_apply] using bf_bits (inputs g .eightButterflies) (packedIndex h _ (mem,s,sig)) lane
  · simpa only [Equiv.symm_apply_apply] using bf_bits (inputs g .fourButterflies) (packedIndex h _ (mem,s,sig)) lane
  · simpa only [Equiv.symm_apply_apply] using bf_bits (inputs g .oneButterfly) (packedIndex h _ (mem,s,sig)) lane
  · exact pw_bits (inputs g .pw) _ _

/-- Every padded position and terminal has a Boolean address in the joint draw. -/
theorem prescribed_of_table {h} (g : Stack (2^(4+h))) (f : Family)
    (ok : ∀ b j, table (E := E) ((net f).eval (inputs g f)) b j = prescribed f.live b j)
    (mem : Bits (memberBits f)) (s : SelectionHandoff.Slot) (i : Fin (2^(4+h))) :
    InnerRelation.Prescribed f.live (2^(Nat.clog 2 f.live)) (terminals f s (inputRow g f mem s i)) := by
  obtain ⟨⟨lane,sig⟩,rfl⟩ := (positionIndex h).surjective i
  rw [terminals_eq]
  intro j
  let pack := packedIndex h _ (mem,s,sig)
  have val := ok (instanceIndex _ (pack,lane)) ((address _).symm j)
  simp only [table, prescribed, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at val
  by_cases lt : j.val < f.live
  · simp only [lt, ite_true, readRow, dite_true] at val
    have yes : (net f).eval (inputs g f) pack lane ⟨j.val,lt⟩ = true := by
      cases hb : (net f).eval (inputs g f) pack lane ⟨j.val,lt⟩ <;> simp_all [bitE]
    simpa [lt, Circuit.bits, readRow, pack] using yes
  · simp [lt]

private theorem all_good {h} (g : Stack (2^(4+h)))
    (ok : ∀ f b j, table (E := E) ((net f).eval (inputs g f)) b j = prescribed f.live b j) :
    InnerRelation.BFTables g ∧ InnerRelation.PWTable g := by
  constructor
  · intro f t s i
    have bf (family : Family) (j : Fin (2^memberBits family)) :=
      prescribed_of_table g family (ok family) ((address _).symm j) s i
    fin_cases f
    · simpa only [inputRow,bfIndex,terminals,memberBits,Equiv.apply_symm_apply] using!
        bf .eightButterflies t
    · simpa only [inputRow,bfIndex,terminals,memberBits,Equiv.apply_symm_apply] using!
        bf .fourButterflies t
    · simpa only [inputRow,bfIndex,terminals,memberBits,Equiv.apply_symm_apply] using!
        bf .oneButterfly t
  · intro s i
    exact prescribed_of_table g .pw (ok .pw) Fin.elim0 s i

end
end MldsaGkr.Reduction.GadgetLayer
