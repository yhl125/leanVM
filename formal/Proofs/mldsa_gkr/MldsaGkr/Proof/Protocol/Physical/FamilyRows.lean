import MldsaGkr.Proof.Protocol.Physical.FamilyNet

namespace MldsaGkr.Proof.Protocol.Physical.Family
open MldsaGkr.Reduction GadgetLayer TerminalDraw FixedProjection MldsaGkr.Bridge
open Reduction.Sets (Terminals butterflyRow pointwiseRow)
open Profiles (Variant)
open Verifier.Sets (Kind params)
open Bridge.Sets (Stack position View)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
variable {E : Type*} [Field E]
variable (v : Variant)

def localRow (f : Kind) (x : View) (m : Fin (2^f.extra)) (s : SelectionHandoff.Slot) :
    _root_.Gadget.Netlist.Bits :=
  match f with
  | .sixteen => butterflyRow (params v) x 0 m s
  | .eight => butterflyRow (params v) x 1 m s
  | .single => butterflyRow (params v) x 2 m s
  | .pointwise => pointwiseRow (params v) x ⟨1024*m.val+s.val,by have : m.val < 2 := m.isLt; omega⟩

private theorem row_hi (f : Kind) (x : View) (m : Fin (2^f.extra)) (s : SelectionHandoff.Slot)
    (j : Nat) (hj : ¬ j < f.inputs v) : localRow v f x m s j = false := by
  have bf (q i a) (h : ¬ j < 119) : butterflyRow (params v) x q i a j = false := by
    rw [butterflyRow]
    cases Reduction.Sets.member (params v) q i.val
    · delta Rows.Parametric.zeroTransform
      simp [show j ≠ 0 by omega]
    · simp only [Bridge.Sets.bf,show j ≠ 0 by omega,show ¬j < 24 by omega,show ¬j < 47 by omega,
        show ¬j < 70 by omega,show ¬j < 93 by omega,h,ite_false]
  cases f
  · exact bf 0 m s hj
  · exact bf 1 m s hj
  · exact bf 2 m s hj
  · have bound : Kind.inputs v .pointwise = 96 + 46*(params v).l := by cases v <;> rfl
    rw [bound] at hj
    rw [localRow,pointwiseRow]
    split
    · simp only [Bridge.Sets.pw,show j ≠ 0 by omega,show ¬j < 1+23*(params v).l by omega,
        show ¬j < 1+46*(params v).l by omega,show ¬j < 24+46*(params v).l by omega,
        show ¬j < 47+46*(params v).l by omega,show ¬j < 70+46*(params v).l by omega,hj,
        ite_false,dite_false]
    · simp only [Rows.Parametric.zeroProduct,show j ≠ 0 by omega,
        show 70+46*(params v).l ≤ j by omega,ite_false,ite_true]
      apply Nat.testBit_lt_two_pow
      exact (MLDSA.Lemmas.ZEncoding.bitValue_lt ..).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

def inputRow {h} (g : Stack (2^(4+h))) (f : Kind) (mem : Bits f.extra)
    (s : SelectionHandoff.Slot) (i : Fin (2^(4+h))) :=
  localRow v f (position g i) (address _ mem) s

def inputs {h} (g : Stack (2^(4+h))) (f : Kind) :
    Predecessor (High h f.extra) (f.inputs v) := fun pack lane j =>
  let z := (packedIndex h f.extra).symm pack
  inputRow v g f z.1 z.2.1 (positionIndex h (lane,z.2.2)) j.val

private theorem input_bits {h} (g : Stack (2^(4+h))) (f : Kind)
    (mem : Bits f.extra) (s : SelectionHandoff.Slot) (sig : Bits h) (lane : Lane) :
    Circuit.input.bits (inputs v g f) (packedIndex h _ (mem,s,sig)) lane =
      inputRow v g f mem s (positionIndex h (lane,sig)) := by
  funext j
  unfold Circuit.bits
  simp only [Circuit.eval, readRow, inputs, Equiv.symm_apply_apply]
  split
  · rfl
  · rename_i hj
    exact (row_hi v f _ _ _ j hj).symm

def terminals (f : Kind) (s : SelectionHandoff.Slot) (b : _root_.Gadget.Netlist.Bits) :=
  match f with
  | .pointwise => Bridge.Sets.evaluate (params v) b
  | _ => Gadget.maskedEval s b

theorem terminals_eq {h} (g : Stack (2^(4+h))) (f : Kind) (mem : Bits f.extra)
    (s : SelectionHandoff.Slot) (sig : Bits h) (lane : Lane) :
    terminals v f s (inputRow v g f mem s (positionIndex h (lane,sig))) =
      (List.range (live f)).map ((net v f).bits (inputs v g f) (packedIndex h _ (mem,s,sig)) lane) := by
  rw [← input_bits]
  cases f <;> simp only [terminals, Gadget.masked_terminals, net, live]
  · simpa only [Equiv.symm_apply_apply] using bf_bits (inputs v g .sixteen) (packedIndex h _ (mem,s,sig)) lane
  · simpa only [Equiv.symm_apply_apply] using bf_bits (inputs v g .eight) (packedIndex h _ (mem,s,sig)) lane
  · simpa only [Equiv.symm_apply_apply] using bf_bits (inputs v g .single) (packedIndex h _ (mem,s,sig)) lane
  · cases v
    · exact pw_bits65 (inputs .dsa65 g .pointwise) _ _
    · exact pw_bits87 (inputs .dsa87 g .pointwise) _ _

/-- Every padded position and terminal has a Boolean address in the joint draw. -/
theorem prescribed_of_table {h} (g : Stack (2^(4+h))) (f : Kind)
    (ok : ∀ b j, table (E := E) ((net v f).eval (inputs v g f)) b j = prescribed (live f) b j)
    (mem : Bits f.extra) (s : SelectionHandoff.Slot) (i : Fin (2^(4+h))) :
    InnerRelation.Prescribed (live f) (2^(Nat.clog 2 (live f))) (terminals v f s (inputRow v g f mem s i)) := by
  obtain ⟨⟨lane,sig⟩,rfl⟩ := (positionIndex h).surjective i
  rw [terminals_eq]
  intro j
  let pack := packedIndex h _ (mem,s,sig)
  have val := ok (instanceIndex _ (pack,lane)) ((address _).symm j)
  simp only [table, prescribed, Equiv.symm_apply_apply, Equiv.apply_symm_apply] at val
  by_cases lt : j.val < (live f)
  · simp only [lt, ite_true, readRow, dite_true] at val
    have yes : (net v f).eval (inputs v g f) pack lane ⟨j.val,lt⟩ = true := by
      cases hb : (net v f).eval (inputs v g f) pack lane ⟨j.val,lt⟩ <;> simp_all [bitE]
    simpa [lt, Circuit.bits, readRow, pack] using yes
  · simp [lt]

theorem all_good {h} (g : Stack (2^(4+h)))
    (ok : ∀ f b j, table (E := E) ((net v f).eval (inputs v g f)) b j = prescribed (live f) b j)
    (i : Fin (2^(4+h))) : Terminals (params v) (position g i) := by
  have good (f : Kind) (m : Fin (2^f.extra)) (s : SelectionHandoff.Slot) :=
    prescribed_of_table v g f (ok f) ((address _).symm m) s i
  constructor
  · intro f m s
    fin_cases f
    · simpa only [inputRow,localRow,terminals,live,Equiv.apply_symm_apply] using! good .sixteen m s
    · simpa only [inputRow,localRow,terminals,live,Equiv.apply_symm_apply] using! good .eight m s
    · simpa only [inputRow,localRow,terminals,live,Equiv.apply_symm_apply] using! good .single m s
  · intro a
    let m : Fin 2 := ⟨a.val/1024,by omega⟩
    let s : Fin 1024 := ⟨a.val%1024,by omega⟩
    have ha : (⟨1024*m.val+s.val,by omega⟩ : Fin 2048) = a := Fin.ext (by dsimp [m,s]; omega)
    simpa only [inputRow,localRow,terminals,live,Equiv.apply_symm_apply,ha] using! good .pointwise m s

end
end MldsaGkr.Proof.Protocol.Physical.Family
