import MldsaGkr.Proof.Protocol.SelectionWeights
import MldsaGkr.Proof.Protocol.GadgetRounds

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction TerminalDraw GadgetLayer
open MldsaGkr.Reduction.SelectionHandoff (Output Pred)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM.Protocol.EndToEnd.Front VerifierProgram Finset
noncomputable section

def wireClaim {k n} (c : Claim E k n) : GadgetClaim :=
  ⟨c.value,List.ofFn c.mu,List.ofFn c.point,List.ofFn c.weights⟩

theorem ofFn_getD {n} {xs : List E} (h : xs.length = n) :
    List.ofFn (fun i : Fin n => xs.getD i.val 0) = xs := by
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  simp only [List.getElem_ofFn,List.getD_eq_getElem _ _ hj]

private theorem parts {h t} (p : SelectionHandoff.Pack E h t) :
    List.ofFn (flatPoint p) = List.ofFn p.sigHigh ++ List.ofFn p.slot ++ List.ofFn p.member := by
  simp only [flatPoint,List.ofFn_fin_append,List.append_assoc]

private theorem slot_sum (f : SelectionHandoff.Slot → E) :
    (∑ b, f (address 10 b)) = ∑ s, f s :=
  (show Bits 10 ≃ SelectionHandoff.Slot from address 10).sum_comp f

private theorem sel_start {h t} (a : Output → E) (B : SelectionHandoff.Rows h t)
    (μ : FixedProjection.Lane → E) (p : SelectionHandoff.Pack E h t) :
    weighted (fun i b => if b then p.slot i else 1-p.slot i)
      (products (fun _ : Pred => (1:E)) ∘ slotRows a B μ p) = selectionStart a B μ p := by
  unfold selectionStart
  rw [← slot_sum (fun s => SelectionHandoff.eqSlot p.slot s *
    ∑ m, SelectionHandoff.slotWeights a m s * SelectionHandoff.contract B μ p m s)]
  simp only [weighted,products,slotRows,Function.comp_apply,one_mul,SelectionHandoff.eqSlot,
    Equiv.symm_apply_apply,weight]

private theorem sel_finish {h t} (a : Output → E) (B : SelectionHandoff.Rows h t)
    (μ : FixedProjection.Lane → E) (p : SelectionHandoff.Pack E h t) (u : SelectionHandoff.Point E) :
    products (fun _ : Pred => (1:E)) (folded bindPairs u (slotRows a B μ p)) =
      SelectionHandoff.evaluate B (SelectionHandoff.publicWeights a u) μ {p with slot := u} := by
  rw [SelectionHandoff.handoff_evaluation]
  unfold products SelectionHandoff.terminal
  apply sum_congr rfl
  intro m _
  rw [one_mul,folded_linear bindPairs (fun row => (row m).a) (fun _ _ _ => rfl),
    folded_linear bindPairs (fun row => (row m).b) (fun _ _ _ => rfl)]
  unfold SelectionHandoff.extend
  rw [← slot_sum (fun s => SelectionHandoff.eqSlot u s * SelectionHandoff.slotWeights a m s),
      ← slot_sum (fun s => SelectionHandoff.eqSlot u s * SelectionHandoff.contract B μ p m s)]
  simp [SelectionHandoff.eqSlot,slotRows]

/-- All ten actual selection rounds and the returned 227 predecessor coefficients, on the physical packs. -/
def selectionLayerSpec {p h t} (hi : p-4 = h) (B : FixedProjection.Predecessor (High h t) 227)
    (a : Output → E) (μ : FixedProjection.Lane → E) (pt : SelectionHandoff.Pack E h t)
    (c : E) (carry : Prop) :
    Spec (selectionLayer p 227 (wireClaim ⟨c,flatPoint pt,μ,a⟩))
      (fun _ => carry ∨ c ≠ scalar (fourth B) μ (flatPoint pt) a)
      (fun out _ => ∃ u : SelectionHandoff.Point E, ∃ y : E,
        out = wireClaim ⟨y,flatPoint {pt with slot := u},μ,SelectionHandoff.publicWeights a u⟩ ∧
        (carry ∨ y ≠ scalar B μ (flatPoint {pt with slot := u})
          (SelectionHandoff.publicWeights a u))) εmsg 0 0 := by
  let w := fun _ : Pred => (1:E)
  let v := slotRows a (rows B) μ pt
  have el : ((List.ofFn (flatPoint pt)).drop h).take 10 = List.ofFn pt.slot := by
    rw [parts,List.append_assoc]
    have split (a b c : List E) : ((a++(b++c)).drop a.length).take b.length = b := by
      rw [List.drop_left,List.take_left]
    simpa only [List.length_ofFn] using split (List.ofFn pt.sigHigh) (List.ofFn pt.slot) (List.ofFn pt.member)
  unfold selectionLayer
  simp only [wireClaim,hi,el]
  apply ((gadgetPackRoundsSpec w pt.slot v c carry).mono (fun _ hp => hp.imp_right (by
    rw [fourth_start,←sel_start]; exact id))
    (fun _ _ hp => hp) le_rfl le_rfl le_rfl).bind'
  · rintro ⟨xs,y⟩
    apply (Spec.ret _).mono _ (fun _ _ hp => hp) le_rfl le_rfl le_rfl
    rintro _ ⟨hl,hw⟩
    let u : SelectionHandoff.Point E := fun i => xs.getD i.val 0
    have xu : List.ofFn u = xs := ofFn_getD hl
    refine ⟨u,y,?_,hw.imp_right ?_⟩
    · rw [←xu]
      have retpt : (List.ofFn (flatPoint pt)).take h ++ List.ofFn u ++
          (List.ofFn (flatPoint pt)).drop (h+10) = List.ofFn (flatPoint {pt with slot := u}) := by
        rw [parts,parts]
        have splice (a b c u : List E) : ((a++b++c).take a.length ++ u) ++
              (a++b++c).drop (a.length+b.length) = a++u++c := by
          rw [←List.length_append,List.drop_left,List.append_assoc a,List.take_left]
        simpa only [List.length_ofFn] using splice (List.ofFn pt.sigHigh) (List.ofFn pt.slot)
          (List.ofFn pt.member) (List.ofFn u)
      rw [retpt]
      exact congrArg (GadgetClaim.mk y (List.ofFn μ) (List.ofFn (flatPoint {pt with slot := u})))
        (selection_weights a u)
    · rw [GadgetLayer.handoff_scalar,←sel_finish]
      exact id

end
end MldsaGkr.Proof.Protocol
