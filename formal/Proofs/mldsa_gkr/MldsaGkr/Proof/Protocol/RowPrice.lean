import MldsaGkr.Proof.Protocol.Tariff
import MldsaGkr.Proof.Protocol.PriceTactics
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge.Records
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

theorem plainRate {v : Nat} (A : MvPolynomial (Fin v) E) (carry extra hg d hd round k xs c dim) :
    Meter.Rate ((localSpec% Sumcheck plainRounds)
      A carry extra hg d hd round k xs c dim) d := by
  induction k generalizing xs c with
  | zero => exact Meter.noMoves (.ret _)
  | succ k ih =>
    unfold_meter
    dsimp only []
    apply Meter.cast
    · simp [List.replicate_succ,sumcheck,sumcheckRoundPoly,
        VerifierProgram.bind_assoc,VerifierProgram.pure_eq,VerifierProgram.ret_bind]
    · apply Meter.uniform (Meter.read _ zero_le)
      intro a _ _
      apply Meter.uniform (Meter.runReadsSucc _ _ _ _ _ le_rfl)
      intro bs l ret
      have len := fits_returns (Fits.reads (extra+1)) _ _ ret
      simp only [dite_eq_left len]
      apply Meter.uniform (Meter.noMoves noMoves_sampleE)
      intro r _ _
      exact Meter.noTail (Meter.mono (ih _ _ _)) fun _ => .ret _

theorem rowRate {p} (carry pr g τ α c) :
    Meter.Rate (rowRoundsSpec (p:=p) carry pr g τ α c) 4 := by
  unfold_meter
  meter_peel
  apply plainRate

theorem linearRate {p} (carry g Ω c) :
    Meter.Rate (linearRoundsSpec (p:=p) carry g Ω c) 2 := by
  unfold_meter
  meter_peel
  apply plainRate

def rowBatchCosts (p : Nat) :=
  List.replicate (14+p+1) 0 ++ Tariff.copies (rounds 4 (14+p)) 4

theorem rowBatchFit (p : Nat) (cs : List PointClaim) :
    Fits (fun _ => True)
      (Fits.workOps (grindingBits (14+p+451+5)) ++ draws (14+p) ++ [.draw] ++ rounds 4 (14+p))
      (rowChallenges p cs) := by
  unfold rowChallenges
  simp only [List.append_assoc]
  refine (Fits.draws _).seq fun _ _ => Fits.sample.seq fun α _ => ?_
  have fit := sumcheckFit 5 (by decide) (by decide) (dot ((powers α 457).drop 451) (cs.map Prod.snd)) (List.replicate (14+p) none)
  simp only [List.length_replicate] at fit
  exact fit.lastSeq fun _ _ => Fits.pure _ trivial

theorem jointFit (k : Nat) : Fits (fun _ => True) (draws k ++ [.draw]) (drawJoint k) :=
  (Fits.draws k).seq fun _ _ => .draw (fun _ => .ret trivial)

theorem noJoint (k : Nat) : NoMoves (drawJoint k) :=
  (noMoves_sampleN k).bind fun _ => .sample fun _ => .ret _

theorem rowBatchBill {p} (hp g β cs hcs carry) :
    Meter.Bill (rowChallengesSpecAll (p:=p) hp g β cs hcs carry) (rowBatchCosts p) := by
  unfold rowChallengesSpecAll rowBatchCosts
  meter_cast
  · refine Meter.seq (xs:=List.replicate (14+p+1) 0) (ys:=Tariff.copies (rounds 4 (14+p)) 4)
      (jointFit (14+p)) (by simp [Verifier.draws]) (Meter.noMoves (noJoint _)) ?_
    rintro ⟨τ,α⟩ _
    apply Meter.noTail
    · have fit := sumcheckFit 5 (by decide) (by decide) (dot ((powers α 457).drop 451) (cs.map Prod.snd)) (List.replicate (14+p) none)
      simp only [List.length_replicate] at fit
      apply Meter.rate_bill fit
      meter_peel
      meter_peel
      apply rowRate
    · exact fun _ => .ret _

theorem ownReadsRate (P : Prop) (ts : List Data.RowTemplate) :
    Meter.Rate ((localSpec% RowConstraints readsSpec) P ts) 0 := by
  induction ts generalizing P with
  | nil => exact Meter.noMoves (.ret _)
  | cons t ts ih =>
    unfold_meter
    dsimp only []
    apply Meter.cast
    · exact List.mapM_cons
    · apply Meter.uniform (Meter.runReads _ _ _ _ _ zero_le)
      intro xs _ _
      exact Meter.noTail (ih _) fun _ => .ret _

theorem fixedRowBill {p} (hp β cs shape g carry) :
    Meter.Bill (fixedRowcheckSpec (p:=p) hp β cs shape g carry) (Tariff.row p) := by
  unfold fixedRowcheckSpec
  apply Meter.cast
  · exact (localSpec% RowConstraints frag_eq) p β cs
  · rw [Tariff.row,List.append_assoc (_ ++ _)]
    change Meter.Bill _ (rowBatchCosts p ++ _)
    apply Meter.seq (rowBatchFit p cs)
    · simp [rowBatchCosts,Tariff.copies,Fits.workOps,grindingBits,draws]
      ; lia
    · unfold rowAfterProductSpec
      meter_peel
      apply rowBatchBill
    · rintro ⟨τ,α,r,c⟩ _
      have f : Fits (fun xs => xs.length = Data.rowTemplates.length)
          (Data.rowTemplates.flatMap fun t => reads (t.columns-t.views))
          ((localSpec% RowConstraints readOwn) Data.rowTemplates) :=
        (mapFit (fun t : Data.RowTemplate => (Fits.reads (t.columns-t.views)).weakening (fun _ _ => trivial)) _)
      refine Meter.prefixRate f (ownReadsRate ..) ?_
      intro xs _
      refine Meter.prefixRate (Fits.reads 11)
        (Meter.runReadsSucc _ _ _ _ 10 (by simp [LeanVM.Protocol.KeccakGkr.errE,rawError,div_eq_mul_inv])) ?_
      intro sb _
      exact Meter.noMoves ((Opening.Priced.checkNoMove _).bind fun _ => .ret _)

theorem rowBill (n : Verifier.Subject) (hp d base β cs shape pending) :
    Meter.Bill (rowcheckSpec n hp d base β cs shape pending) (Tariff.row n.depth) := by
  unfold rowcheckSpec
  meter_winner <;> apply fixedRowBill

end
end MldsaGkr.Proof.Protocol

