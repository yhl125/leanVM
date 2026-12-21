import MldsaGkr.Proof.Protocol.RowPrice
import MldsaGkr.Proof.Protocol.Indexed.Tariff
import MldsaGkr.Proof.Protocol.Indexed.PriceTactics

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Profiles (Variant layout)
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge.Records
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

theorem plainRate {v : Nat} (A : MvPolynomial (Fin v) E) (carry extra hg d hd round k xs c dim) :
    Meter.Rate ((localSpec% Physical.Sumcheck Physical.plainRounds)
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

theorem rowRate (v : Variant) {p} (carry pr g τ α c) :
    Meter.Rate (Physical.rowRoundsSpec v (p:=p) carry pr g τ α c) 4 := by
  unfold_meter
  meter_peel
  apply plainRate

theorem linearRate {p} (carry g Ω c) :
    Meter.Rate (Physical.linearRoundsSpec (p:=p) carry g Ω c) 2 := by
  unfold_meter
  meter_peel
  apply plainRate

variable (v : Variant)

def rowBatchCosts (p : Nat) :=
  List.replicate (Physical.Row.dim v p+1) 0 ++ Protocol.Tariff.copies (rounds 4 (Physical.Row.dim v p)) 4

theorem rowBatchFit (p : Nat) (cs : List PointClaim) :
    Fits (fun _ => True)
      (Fits.workOps (grindingBits (Physical.Row.dim v p+(layout v).equations+5)) ++ draws (Physical.Row.dim v p) ++ [.draw] ++ rounds 4 (Physical.Row.dim v p))
      (Physical.rowChallenges v p cs) := by
  delta Physical.rowChallenges
  simp only [List.append_assoc]
  refine (Fits.draws _).seq fun _ _ => Fits.sample.seq fun α _ => ?_
  have fit := sumcheckFit 5 (by decide) (by decide) (dot ((powers α ((layout v).equations+6)).drop (layout v).equations) (cs.map Prod.snd)) (List.replicate (Physical.Row.dim v p) none)
  simp only [List.length_replicate] at fit
  exact fit.lastSeq fun _ _ => Fits.pure _ trivial

variable (P : Params) (hP : Wide P)

theorem rowBatchBill {p} (hp g β cs hcs carry) :
    Meter.Bill (Physical.rowChallengesSpecAll P hP (d:=p) hp g β cs hcs carry) (rowBatchCosts (variant P hP) p) := by
  delta Physical.rowChallengesSpecAll rowBatchCosts
  meter_cast
  · refine Meter.seq (xs:=List.replicate (Physical.Row.dim (variant P hP) p+1) 0) (ys:=Protocol.Tariff.copies (rounds 4 (Physical.Row.dim (variant P hP) p)) 4)
      (jointFit (Physical.Row.dim (variant P hP) p)) (by simp [Verifier.draws]) (Meter.noMoves (noJoint _)) ?_
    rintro ⟨τ,α⟩ _
    apply Meter.noTail
    · have fit := sumcheckFit 5 (by decide) (by decide) (dot ((powers α ((layout (variant P hP)).equations+6)).drop (layout (variant P hP)).equations) (cs.map Prod.snd)) (List.replicate (Physical.Row.dim (variant P hP) p) none)
      simp only [List.length_replicate] at fit
      apply Meter.rate_bill fit
      meter_peel
      meter_peel
      apply rowRate
    · exact fun _ => .ret _

theorem ownReadsRate (keep : Prop) (ts : List Verifier.Sets.Data.RowTemplate) :
    Meter.Rate ((localSpec% Physical.RowConstraints Physical.readsSpec) keep ts) 0 := by
  induction ts generalizing keep with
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
    Meter.Bill (Physical.fixedRowcheckSpec P hP (p:=p) hp β cs shape g carry) (Tariff.row (variant P hP) p) := by
  delta Physical.fixedRowcheckSpec
  apply Meter.cast
  · exact (localSpec% Physical.RowConstraints Physical.frag_eq) (variant P hP) p β cs
  · delta Tariff.row
    dsimp only []
    rw [List.append_assoc (_ ++ _)]
    change Meter.Bill _ (rowBatchCosts (variant P hP) p ++ _)
    apply Meter.seq (rowBatchFit (variant P hP) p cs)
    · simp [rowBatchCosts,Protocol.Tariff.copies,Fits.workOps,grindingBits,draws]
      ; lia
    · delta Physical.rowAfterProductSpec
      meter_peel
      apply rowBatchBill
    · rintro ⟨τ,α,r,c⟩ _
      have f : Fits (fun xs => xs.length = (Verifier.Sets.Data.rowTemplates (variant P hP)).length)
          ((Verifier.Sets.Data.rowTemplates (variant P hP)).flatMap fun t => reads (t.columns-t.views))
          ((localSpec% Physical.RowConstraints Physical.readOwn) (Verifier.Sets.Data.rowTemplates (variant P hP))) :=
        (mapFit (fun t : Verifier.Sets.Data.RowTemplate => (Fits.reads (t.columns-t.views)).weakening (fun _ _ => trivial)) _)
      refine Meter.prefixRate f (ownReadsRate ..) ?_
      intro xs _
      refine Meter.prefixRate (Fits.reads 11)
        (Meter.runReadsSucc _ _ _ _ 10 (by simp [LeanVM.Protocol.KeccakGkr.errE,rawError,div_eq_mul_inv])) ?_
      intro sb _
      exact Meter.noMoves ((Opening.Priced.checkNoMove _).bind fun _ => .ret _)

theorem rowBill (n : Verifier.Sets.Subject (variant P hP)) (hp d base β cs shape pending) :
    Meter.Bill (Physical.rowcheckSpec P hP n hp d base β cs shape pending) (Tariff.row (variant P hP) n.depth) := by
  delta Physical.rowcheckSpec
  meter_winner <;> apply fixedRowBill

end
end MldsaGkr.Proof.Protocol.Indexed
