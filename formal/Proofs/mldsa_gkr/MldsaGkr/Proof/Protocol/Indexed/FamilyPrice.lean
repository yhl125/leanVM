import MldsaGkr.Proof.Protocol.FamilyPrice
import MldsaGkr.Proof.Protocol.Indexed.ChainPrice

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Profiles (Variant layout)
open LeanVM (log2Ceil)
open Verifier.Sets (Kind)
open Physical.Family (live stage_width)
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

variable (v : Variant)

private def layerPlan (width : Nat) : LayerOp → List Op
  | (_,some gates) => fixedOps width gates.length | (_,none) => rounds 2 10

def coreCosts (h : Nat) (f : Kind) (t : Nat) := List.replicate (Physical.startBits h f) 0 ++ [0] ++
  Protocol.Tariff.withTail t (layerCosts (High h f.extra)) (layerCode (Physical.Family.net v f))
private def corePlan (h : Nat) (f : Kind) :=
  Fits.workOps (grindingBits (Physical.startBits h f)) ++ Verifier.draws (Physical.startBits h f) ++ [.read] ++
    (layerCode (Physical.Family.net v f)).flatMap (layerPlan (High h f.extra))
private def targetsCosts (f : Kind) (t : Nat) := List.replicate (if f.family = .pw then 0 else 8) t

private theorem familyFitCore (h : Nat) (f : Kind) :
    Fits (fun _ => True) (corePlan v h f) (Physical.familyCore v (h:=h) f) := by
  let k := High h f.extra
  delta corePlan Physical.familyCore
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun xs len => Fits.scalar.seq fun _ _ =>
    (Fits.check _).seq fun _ _ => ?_
  have pt : (nativeInitial (4+k) (live f) xs).point.length=k := by
    change xs.length=Physical.startBits h f at len
    simp [nativeInitial,len,Physical.startBits,Physical.instanceBits,k]
  apply Fits.weakening (Q:=fun x : GadgetClaim => x.point.length=k) (R:=fun _ => True) _ (fun _ _ => trivial)
  apply foldFit (Q:=fun x : GadgetClaim => x.point.length=k) (hb:=pt)
  rintro c len ⟨width,gs⟩
  cases gs with
  | none =>
    have enough : 4+h-4+10 ≤ c.point.length := by rw [len]; dsimp [k,High]; lia
    exact (selectionFit (4+h) width c enough).weakening fun _ eq => eq.trans len
  | some gates =>
    have fit := fixedFit width gates c
    rw [len] at fit
    exact fit

private theorem layer_length (width t : Nat) (op : LayerOp) :
    (layerCosts width t op).length = (layerPlan width op).length := by
  obtain ⟨w,gs⟩ := op
  cases gs with
  | none => simp [layerCosts,layerPlan,Protocol.Tariff.copies]
  | some gates => exact fixedLength width gates.length t

private theorem coreLength (h : Nat) (f : Kind) (t : Nat) :
    (coreCosts v h f t).length=(corePlan v h f).length := by
  simp only [coreCosts,corePlan,grindingBits,Fits.workOps,ite_true,List.nil_append,List.length_append,
    Verifier.draws,List.length_replicate]
  rw [Protocol.Tariff.tail_length _ _ _ (layer_length _)]
  rfl

private theorem familySchedule (h : Nat) (f : Kind) (t : Nat) :
    Tariff.family v (4+h) f t =
      coreCosts v h f (Protocol.Tariff.atTargets f.family t) ++ targetsCosts f t := by
  have width : 4+h+10+f.extra = 4+High h f.extra := by unfold High; lia
  have last : log2Ceil ((f.layers v).getLast?.getD []).length = Nat.clog 2 (live f) := by
    rw [Physical.Family.stage_width]; cases f <;> decide
  delta Tariff.family coreCosts
  rw [←Physical.Family.native_layers]
  simp only [Protocol.Tariff.gadget,nativeLayers,Protocol.Tariff.tail_map,width,last,Physical.startBits,Physical.instanceBits,targetsCosts,
    Nat.add_sub_cancel_left,List.append_assoc]
  congr 1
  congr 1
  apply congrArg₂ List.append
  · apply congrArg (fun u => Protocol.Tariff.withTail _ u _)
    funext r x
    rcases x with ⟨layer,i⟩
    dsimp only
    split <;> rfl
  · split <;> rfl

theorem coreBill {h T t hT} (le : T ≤ rawError t) (f hp g carry) :
    Meter.Bill (Physical.familyCoreSpecAll v T hT (h:=h) f hp g carry) (coreCosts v h f t) := by
  unfold coreCosts
  simp only [List.append_assoc,List.singleton_append]
  delta Physical.familyCoreSpecAll
  refine Meter.seq (Fits.draws (Physical.startBits h f)) (by simp) (Meter.noMoves (noMoves_sampleN _)) ?_
  intro xs len
  meter_choose len
  apply Meter.preRead zero_le
  intro y
  meter_cast
  apply Meter.preCheck
  intro _ _
  meter_peel
  apply chainBill le

private theorem targetsRate {T t} {hT : T ≤ εmsg} (le : T ≤ rawError t) (p : Nat) (f : Verifier.Family) (c : GadgetClaim) (P : Prop) :
    Meter.Rate ((localSpec% Physical.Gadget Physical.targetsSpec) T hT p f c P) t := by
  unfold_meter
  by_cases eq : f=.pw
  · meter_choose eq
    apply Meter.noMoves
    simp only [eq,ite_true]
    exact .ret _
  · meter_choose eq
    meter_reindex
    case p => rw [ite_eq_right eq]
    case d => simp [targetLead,eq]
    case b => funext x hist; cases x; simp [eq]
    apply Meter.noTail (Meter.runReadsSucc _ _ _ _ _ le)
    exact fun _ => (Opening.Priced.checkNoMove _).bind fun _ => .ret _

private theorem atTargets_le (f) {T t} (le : T ≤ rawError t) :
    targetLead f T ≤ rawError (Protocol.Tariff.atTargets f t) := by
  unfold targetLead Protocol.Tariff.atTargets
  split
  · exact le
  · exact zero_le

theorem fixedFamilyBill {h T t hT} (le : T ≤ rawError t) (hp f g carry) :
    Meter.Bill (Physical.fixedGadgetSpecAll v T hT (h:=h) hp f g carry) (Tariff.family v (4+h) f t) := by
  delta Physical.fixedGadgetSpecAll
  meter_cast
  rw [familySchedule v h f t]
  refine Meter.seq (familyFitCore v h f) (coreLength v h f _) (coreBill v (atTargets_le _ le) f hp g carry) ?_
  intro out _
  by_cases eq : f.family = .pw
  · meter_peel
    apply Meter.noMoves
    rw [eq]
    simp [readTargets]
    exact .ret _
  · rw [targetsCosts,ite_eq_right eq]
    have fit : Fits (fun _ => True) (reads 8) (readTargets (4+h) f.family out) := by
      unfold readTargets
      simp only [ite_eq_right eq]
      exact (Fits.reads 8).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial
    apply Meter.rate_bill fit
    meter_peel
    apply targetsRate le

theorem familyBill {T t hT} (le : T ≤ rawError t) (n : Verifier.Sets.Subject v) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 23) (d base f pending) :
    Meter.Bill (Physical.gadgetSpec v T hT n (h:=h) he hp d base f pending) (Tariff.family v n.depth f t) := by
  delta Physical.gadgetSpec
  meter_peel
  rw [show Tariff.family v n.depth f t=Tariff.family v (4+h) f t from congrArg (fun p => Tariff.family v p f t) he]
  meter_winner <;> apply fixedFamilyBill v le hp

end
end MldsaGkr.Proof.Protocol.Indexed
