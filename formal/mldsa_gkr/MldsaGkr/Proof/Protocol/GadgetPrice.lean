import MldsaGkr.Proof.Protocol.Tariff
import MldsaGkr.Proof.Protocol.PriceTactics
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 16000

theorem phaseRate {V : Type} (combine : E → V → V → V) (K weight mode count carry step)
    (price : ∀ {k} (r : Fin (k+1) → E) v c, Meter.Rate (step r v c) 3)
    {n} (r : Fin n → E) (v : Bits n → V) c :
    Meter.Rate ((localSpec% GadgetRounds phase)
      combine K weight mode count carry step r v c) 3 := by
  induction n generalizing c with
  | zero =>
    unfold_meter
    simp only [Nat.recAux] 
    exact Meter.noMoves (.ret _)
  | succ n ih =>
    unfold_meter
    simp only [Nat.recAux] 
    repeat meter_cast
    apply Meter.uniform (price ..)
    rintro ⟨x,y⟩ _ _
    exact Meter.noTail (ih _ _ _) fun _ => .ret _

macro "zero_scalar" : tactic => `(tactic| (apply Meter.uniform (Meter.read _ zero_le); intro _ _ _))
macro "paid_scalar" : tactic => `(tactic| (apply Meter.uniform (Meter.read _ le_rfl); intro _ _ _))

theorem packRate {I : Type} [Fintype I] (w : I → E) {n : Nat} (r : Fin n → E) v c carry :
    Meter.Rate (gadgetPackRoundsSpec w r v c carry) 3 := by
  unfold gadgetPackRoundsSpec
  dsimp only [id_eq]
  apply phaseRate
  intro k r v c
  dsimp only [id_eq]
  meter_cast
  zero_scalar
  paid_scalar
  exact Meter.noMoves (noMoves_sampleE.bind fun _ => .ret _)

theorem positionRate {n : Nat} (κ : E) (v : Bits n → PositionRow E) c carry :
    Meter.Rate (gadgetPositionRoundsSpec κ v c carry) 3 := by
  unfold gadgetPositionRoundsSpec
  dsimp only []
  repeat meter_cast
  meter_peel
  apply phaseRate
  intro k r v c
  dsimp only [id_eq]
  meter_cast
  zero_scalar
  zero_scalar
  paid_scalar
  exact Meter.noMoves (noMoves_sampleE.bind fun _ => .ret _)

theorem selectionRate {p h t} (hi B a μ pt c carry) :
    Meter.Rate (selectionLayerSpec (p:=p) (h:=h) (t:=t) hi B a μ pt c carry) 3 := by
  have el : ((List.ofFn (flatPoint pt)).drop h).take 10 = List.ofFn pt.slot := by
    rw [(localSpec% SelectionLayer parts) pt,List.append_assoc]
    have mid (a b c : List E) : ((a++(b++c)).drop a.length).take b.length=b := by
      rw [List.drop_left,List.take_left]
    simpa only [List.length_ofFn] using mid (List.ofFn pt.sigHigh) (List.ofFn pt.slot) (List.ofFn pt.member)
  unfold selectionLayerSpec
  dsimp only []
  apply Meter.cast
  · simp only [selectionLayer,wireClaim,hi,el]
  apply Meter.noTail
  · meter_peel
    apply packRate
  · exact fun _ => .ret _

theorem fixedLayerBill {k live n} (L B c carry dim) : Meter.Bill (fixedLayerSpec (k:=k) (live:=live)
    (n:=n) L B c carry dim) (Tariff.fixedLayer k (Nat.clog 2 live)) := by
  unfold Tariff.fixedLayer
  simp only [List.append_assoc]
  unfold fixedLayerSpec
  dsimp only []
  meter_reindex
  case p =>
    simp only [wireClaim,List.length_map,List.length_ofFn,dim]
    rfl
  all_goals try rfl
  refine Meter.prefixRate (Fits.reads 47) (Meter.runReadsSucc _ _ _ 0 46 zero_le) ?_
  intro prod len
  simp only [dite_eq_left len]
  let m := fun i : Fin 47 => prod.getD i.val 0
  have mv : List.ofFn m = prod := ofFn_getD len
  repeat meter_cast
  split
  · rename_i pass
    meter_reindex
    case p => simp only [require,pass,ite_true]; rfl
    apply Meter.preWork le_rfl
    intro _
    apply Meter.preSample
    intro s
    have packFit := sumcheckFit 3 (by decide) (by decide) (polyEval (List.ofFn m) s) ((List.ofFn c.point).map some)
    simp only [List.length_map,List.length_ofFn] at packFit
    refine Meter.prefixRate packFit ?_ ?_
    · meter_peel
      apply packRate
    · rintro ⟨rs,y⟩ _
      have posFit := sumcheckFit 4 (by decide) (by decide) y (List.replicate (Nat.clog 2 live) none)
      simp only [List.length_replicate] at posFit
      refine Meter.prefixRate posFit ?_ ?_
      · meter_peel
        meter_peel
        apply positionRate
      · rintro ⟨us,v⟩ U
        apply Meter.preRead zero_le
        intro z
        apply Meter.preRead zero_le
        intro x
        apply Meter.preRead le_rfl
        intro y
        apply Meter.noMoves
        exact (Opening.Priced.checkNoMove _).bind fun _ =>
          (show NoMoves (grindProofOfWork (grindingBits 2)) from .ret ()).bind fun _ =>
            noMoves_sampleE.bind fun _ => .ret _
  · rename_i reject
    meter_reindex
    case p => simp only [require,reject,ite_false]; rfl
    exact Meter.noMoves .fail

end
end MldsaGkr.Proof.Protocol

