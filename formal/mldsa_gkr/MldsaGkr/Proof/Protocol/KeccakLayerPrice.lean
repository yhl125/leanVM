import MldsaGkr.Proof.Protocol.KeccakRates
import MldsaGkr.Proof.Protocol.Tariff
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 18000

theorem grindLeafRate {pre : List Ev → Prop} {post : Unit → List Ev → Prop} {T ε k}
    (b h hT) (le : T≤rawError k) : Meter.Rate (Spec.grindP (Pre:=pre) (Post:=post) (T:=T) (εmax:=ε) b h hT) k := by
  cases b with
  | zero => exact Meter.noMoves (.ret _)
  | succ b =>
    have atWork : ∀ base, pre base → post () (base++[Ev.grind (b+1)]) := by
      simpa [Spec.grindEvs] using h
    exact ⟨(Meter.grind (hb:=Nat.succ_ne_zero b) (h:=atWork) (hT:=hT) _ le).bound⟩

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
    Meter.Bill (KeccakGkr.tailSpec (L₀:=1) (εmax:=ε) (T:=0) hs hc R Tq P c shape s res hres res2 hres2 hβ) [2,2,2,0] := by
  unfold KeccakGkr.tailSpec
  refine Meter.prefixRate (Fits.reads 3) (doomReadsRate _ _ _ _ (by simp [errRaw,show grindingBits 2=0 by decide])) ?_
  intro t _
  apply Meter.noMoves
  exact (Opening.Priced.checkNoMove _).bind fun _ =>
    (show NoMoves (grindProofOfWork (grindingBits 2)) from .ret ()).bind fun _ =>
      noMoves_sampleE.bind fun _ => .ret _

theorem krLayerBill (hs : Stable C) (hc R Tq step P c shape h46 h3 hβ) :
    Meter.Bill (layerSpec (L₀:=1) (εmax:=ε) (T:=0) hs hc R Tq step P c shape h46 h3 hβ)
      (Tariff.fixedLayer c.point.length keccakLocalBits) := by
  unfold Tariff.fixedLayer
  simp only [List.append_assoc]
  unfold layerSpec
  apply Meter.congr
  refine Meter.prefixRate (Fits.reads 47) (doomReadsRate _ _ _ _ zero_le) ?_
  intro product len
  apply Meter.preCheck
  intro _ _
  refine Meter.seq (xs:=[46]) (Fits.grind (grindingBits (productBits-1))) (by decide) ?_ ?_
  · apply Meter.rate_bill (n:=46) (Fits.grind _)
    meter_peel
    apply grindLeafRate
    simp [errRaw]
  · intro _ _
    simp only [dite_eq_left len]
    apply Meter.preSample
    intro s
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

theorem krLayerLength (k : Nat) : (Tariff.fixedLayer k keccakLocalBits).length=(keccakLayerOps k).length := by
  simp [Tariff.fixedLayer,keccakLayerOps,Tariff.copies,reads,Fits.workOps,grindingBits_product,Nat.add_assoc]

theorem krLayersBill (hs : Stable C) (hc R qk P h46 h3 hβ n d len c shape) :
    Meter.Bill (layersSpec (L₀:=1) (εmax:=ε) (T:=0) hs hc R qk P h46 h3 hβ n d len c shape)
      (List.replicate n (Tariff.fixedLayer (P+1) keccakLocalBits)).flatten := by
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

