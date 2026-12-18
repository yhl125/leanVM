import MldsaGkr.Proof.Protocol.GadgetPrice
namespace MldsaGkr.Proof.Protocol
open LeanVM (log2Ceil)

variable {α : Type}
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 20000

def layerCosts (width t : Nat) : LayerOp → List Nat
  | (_,some gates) => Tariff.fixedLayer width (log2Ceil gates.length) t
  | (_,none) => Tariff.copies (rounds 2 10) 3

theorem fixedLength (width gates t : Nat) :
    (Tariff.fixedLayer width (log2Ceil gates) t).length=(fixedOps width gates).length := by
  simp [Tariff.fixedLayer,fixedOps,Tariff.copies,reads,Fits.workOps,
    grindingBits,Nat.add_assoc]

theorem wireBill {L T : ℝ≥0∞} {k n : Nat} {F : GadgetClaim → VerifierProgram α} {post : α → List Ev → Prop}
    {pre : Claim E k n → Prop} {S : ∀ c, Spec (F (wireClaim c)) (fun _ => pre c) post εmsg L T}
    {cost} (out : GadgetClaim) (hs : ∀ c, Meter.Bill (S c) cost) :
    Meter.Bill ((localSpec% LayerChain fromWire) S out) cost := by
  unfold_meter
  apply Meter.casesPre
  intro c
  by_cases eq : out=wireClaim c
  · subst out
    split
    · rename_i loop
      rw [Subsingleton.elim loop rfl]
      dsimp only []
      meter_peel
      exact hs c
    · contradiction
  · simp only [dite_eq_right eq]
    meter_peel
    exact Meter.dead

theorem chainBill {T a hT} (le : T ≤ rawError a) {p h t inputs n} (hi : p-4=h) (C : Circuit inputs n) (hc : endsFixed C)
    (B : Predecessor (High h t) inputs) (c : Claim E (High h t) n) (carry : Prop) :
    Meter.Bill (layerChainSpec T hT hi C hc B c carry) (Tariff.withTail a (layerCosts (High h t)) (layerCode C)) := by
  induction C with
  | input => exact Meter.noMoves (.ret _)
  | @fixed prev live prior L ih =>
    unfold layerChainSpec
    simp only [layerCode,Tariff.withTail,layerCosts,List.length_map,List.length_ofFn]
    repeat meter_cast
    have fit := fixedFit prev ((List.ofFn L).map wireGate) (wireClaim c)
    simp only [wireClaim,List.length_ofFn,List.length_map] at fit
    refine Meter.seq fit (fixedLength ..) ?_ ?_
    · meter_peel
      rw [layerLog]
      apply fixedLayerBill (nextCost_le le _)
    · intro out _
      apply wireBill
      exact ih hc
  | select prior ih =>
    unfold layerChainSpec
    simp only [layerCode,Tariff.withTail,layerCosts]
    repeat meter_cast
    rcases c with ⟨val,point,μ,a⟩
    dsimp only []
    meter_rec
    intro _
    let pt := segments (h:=h) (t:=t) point
    let claim : Claim E (High h t) 234 := ⟨val,flatPoint pt,μ,a⟩
    have enough : p-4+10 ≤ (wireClaim claim).point.length := by simp [wireClaim,claim,High,hi]
    refine Meter.prefixRate (selectionFit p 227 (wireClaim claim) enough) (selectionRate ..) ?_
    intro out _
    meter_peel
    apply wireBill
    exact ih hc.2

end
end MldsaGkr.Proof.Protocol

