import MldsaGkr.Proof.Protocol.KeccakRates
import MldsaGkr.Proof.Protocol.Tariff
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

theorem krPackFit (rs : List E) (v : E) :
    Fits (fun r : E × List E => r.2.length=rs.length) (rounds 2 rs.length) (keccakPackRounds rs v) := by
  induction rs generalizing v with
  | nil => exact Fits.ret rfl
  | cons r rs ih =>
    unfold keccakPackRounds
    rw [show rounds 2 (r::rs).length=reads 2 ++ [.draw] ++ rounds 2 rs.length by simp [rounds,List.replicate_succ]]
    rw [List.append_assoc]
    refine (roundPolyFit 3 (by decide) (by decide) v (some r)).seq fun msg _ => Fits.sample.seq fun x _ => ?_
    exact (ih _).lastSeq fun (_,_) hr => Fits.pure _ (by simpa using hr)

variable {β : Type} [Finite β] {C : List Ev → Set β} {ε : ℝ≥0∞}

theorem krTailBill (hs : Stable C) (hc R Tq P c shape s res hres res2 hres2 hβ) :
    Meter.Bill (KeccakGkr.tailSpec (L₀:=1) (εmax:=ε) (T:=(↑(1 : ℕ) : ℝ≥0∞) * errE 2) hs hc R Tq P c shape s res hres res2 hres2 hβ) [4,4,4,0] := by
  unfold KeccakGkr.tailSpec
  refine Meter.prefixRate (Fits.reads 3) (doomReadsRate _ _ _ _ (by simp only [Nat.cast_one,one_mul,errE_add]; simp [errRaw])) ?_
  intro t _
  apply Meter.noMoves
  exact (Opening.Priced.checkNoMove _).bind fun _ =>
    noMoves_sampleE.bind fun _ => .ret _

theorem krLayerBill (hs : Stable C) (hc R Tq step P c shape h92 h3 hβ) :
    Meter.Bill (layerSpec (L₀:=1) (εmax:=ε) (T:=(↑(1 : ℕ) : ℝ≥0∞) * errE 2) hs hc R Tq step P c shape h92 h3 hβ)
      (Tariff.keccakLayer c.point.length) := by
  unfold Tariff.keccakLayer
  simp only [List.append_assoc]
  unfold layerSpec
  apply Meter.congr
  refine Meter.prefixRate (Fits.reads 47) (doomReadsRate _ _ _ _ (by simp [errRaw])) ?_
  intro product len
  apply Meter.preCheck
  intro _ _
  simp only [dite_eq_left len]
  apply Meter.preSample
  intro t
  let s := keccakLayerPoint t
  refine Meter.prefixRate (krPackFit c.point (polyEval product s)) ?_ ?_
  · meter_peel
    apply krPackRate
    simp [errRaw]
  · intro res hres
    have shape' : res.2.length=P+1 := hres.trans shape.2.1
    meter_choose shape'
    have fit := sumcheckFit 4 (by decide) (by decide) res.1 (List.replicate 11 none)
    simp only [List.length_replicate] at fit
    refine Meter.prefixRate fit ?_ ?_
    · meter_peel
      apply krPlainRate
      · exact Or.inr rfl
      · simp [errRaw]
    · intro res2 len2
      meter_choose len2
      meter_peel
      apply krTailBill

theorem krLayerLength (k : Nat) : (Tariff.keccakLayer k).length=(keccakLayerOps k).length := by
  simp [Tariff.keccakLayer,keccakLayerOps,Tariff.copies,reads,Nat.add_assoc]

theorem krLayersBill (hs : Stable C) (hc R qk P h92 h3 hβ n d len c shape) :
    Meter.Bill (layersSpec (L₀:=1) (εmax:=ε) (T:=(↑(1 : ℕ) : ℝ≥0∞) * errE 2) hs hc R qk P h92 h3 hβ n d len c shape)
      (List.replicate n (Tariff.keccakLayer (P+1))).flatten := by
  induction n generalizing d c with
  | zero => exact Meter.noMoves (.ret _)
  | succ n ih =>
    rw [layersSpec,List.replicate_succ,List.flatten_cons]
    have fit := keccakLayerFit (P+4) d c
    rw [shape.2.1] at fit
    refine Meter.seq fit (krLayerLength _) ?_ ?_
    · meter_peel
      rw [←shape.2.1]
      apply krLayerBill
    · intro next _
      split
      · meter_peel
        exact ih _ _ _ _
      · meter_peel
        exact Meter.dead

end
end MldsaGkr.Proof.Protocol

