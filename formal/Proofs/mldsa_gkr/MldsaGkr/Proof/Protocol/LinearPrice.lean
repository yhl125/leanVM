import MldsaGkr.Proof.Protocol.RowPrice
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 16000

def linearBatchCosts (p : Nat) := List.replicate (20+p+1) 0 ++ Tariff.copies (rounds 2 (22+p)) 2
def linearBatchOps (p : Nat) := Fits.workOps (grindingBits (20+p+685-1)) ++ Verifier.draws 20 ++ Verifier.draws p ++
  [.draw] ++ rounds 2 (22+p)

theorem linearBatchFit (p : Nat) (rhs) : Fits (fun _ => True) (linearBatchOps p) (linearChallenges p rhs) := by
  unfold linearBatchOps linearChallenges
  simp only [List.append_assoc]
  refine (Fits.draws _).seq fun τ _ => (Fits.draws _).seq fun y _ =>
    Fits.sample.seq fun t _ => ?_
  have fit := sumcheckFit 3 (by decide) (by decide) (rhs τ y t) (List.replicate (22+p) none)
  simp only [List.length_replicate] at fit
  exact fit.lastSeq fun _ _ => Fits.pure _ trivial

theorem linearBatchBill {p} (hp carry g rows rhs e) :
    Meter.Bill (linearChallengesSpecAll (p:=p) hp carry g rows rhs e) (linearBatchCosts p) := by
  unfold linearChallengesSpecAll linearBatchCosts
  meter_cast
  change Meter.Bill _ (List.replicate (20+p+1) 0 ++ Tariff.copies (rounds 2 (22+p)) 2)
  refine Meter.seq (jointFit (20+p)) (by simp [Verifier.draws]) (Meter.noMoves (noJoint _)) ?_
  rintro ⟨xs,t⟩ _
  dsimp only []
  meter_cast
  apply Meter.noTail
  · have fit := sumcheckFit 3 (by decide) (by decide) (rhs (xs.take 20) (xs.drop 20) t)
      (List.replicate (LinearConsistency.roundCount p) none)
    simp only [List.length_replicate] at fit
    have len : 22+p=LinearConsistency.roundCount p := by unfold LinearConsistency.roundCount LinearConsistency.wordDim; lia
    rw [len]
    apply Meter.rate_bill fit
    meter_peel
    meter_peel
    apply linearRate
  · exact fun _ => .ret _

theorem matrixBill {T t hT} (le : T ≤ rawError t) (n : Verifier.Subject) (hp d q keep os k cs rows pub mat) :
    Meter.Bill (linearMatrixSpec T hT n hp d q keep os k cs rows pub mat) (Tariff.linear n.depth t) := by
  unfold linearMatrixSpec
  meter_cast
  change Meter.Bill _ (linearBatchCosts n.depth ++ List.replicate 64 t)
  apply Meter.seq (linearBatchFit _ _)
  · simp [linearBatchCosts,linearBatchOps,Tariff.copies,Fits.workOps,grindingBits,Verifier.draws]
    ; lia
  · apply linearBatchBill
  · rintro ⟨τ,y,t,r,c⟩ _
    refine Meter.prefixRate (Fits.reads 64) (Meter.runReadsSucc _ _ _ _ 63 le) ?_
    intro ss _
    exact Meter.noMoves ((Opening.Priced.checkNoMove _).bind fun _ => .ret _)

theorem linearBill {T t hT} (le : T ≤ rawError t) (n : Verifier.Subject) {h} (he hp d base os k vs ho hk hs) :
    Meter.Bill (lincheckSpec T hT n (h:=h) he hp d base os k vs ho hk hs) (Tariff.linear n.depth t) := by
  unfold lincheckSpec
  meter_winner <;> unfold_meter <;> apply matrixBill le

end
end MldsaGkr.Proof.Protocol

