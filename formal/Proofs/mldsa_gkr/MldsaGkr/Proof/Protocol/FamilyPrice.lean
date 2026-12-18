import MldsaGkr.Proof.Protocol.ChainPrice
namespace MldsaGkr.Proof.Protocol
open LeanVM (log2Ceil)
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 30000

private def layerPlan (width : Nat) : LayerOp → List Op
  | (_,some gates) => fixedOps width gates.length | (_,none) => rounds 2 10

private def startBits (h : Nat) (f : TerminalDraw.Family) := 4+High h (memberBits f)+Nat.clog 2 f.live
def coreCosts (h : Nat) (f : TerminalDraw.Family) (t : Nat) := List.replicate (startBits h f) 0 ++ [0] ++
  Tariff.withTail t (layerCosts (High h (memberBits f))) (layerCode (net f))
private def corePlan (h : Nat) (f : TerminalDraw.Family) :=
  Fits.workOps (grindingBits (startBits h f)) ++ Verifier.draws (startBits h f) ++ [.read] ++
    (layerCode (net f)).flatMap (layerPlan (High h (memberBits f)))
private def targetsCosts (f : TerminalDraw.Family) (t : Nat) := List.replicate (if stage f = .pw then 0 else 8) t

private theorem familyFitCore (h : Nat) (f : TerminalDraw.Family) :
    Fits (fun _ => True) (corePlan h f) (familyCore (h:=h) f) := by
  let k := High h (memberBits f)
  unfold corePlan familyCore
  simp only [List.append_assoc]
  refine (Fits.grind _).seq fun _ _ => (Fits.draws _).seq fun xs len => Fits.scalar.seq fun _ _ =>
    (Fits.check _).seq fun _ _ => ?_
  have pt : (nativeInitial (4+k) f.live xs).point.length=k := by
    change xs.length=startBits h f at len
    simp [nativeInitial,len,startBits,k]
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
  | none => simp [layerCosts,layerPlan,Tariff.copies]
  | some gates => exact fixedLength width gates.length t

private theorem coreLength (h : Nat) (f : TerminalDraw.Family) (t : Nat) :
    (coreCosts h f t).length=(corePlan h f).length := by
  simp only [coreCosts,corePlan,grindingBits,Fits.workOps,ite_true,List.nil_append,List.length_append,
    Verifier.draws,List.length_replicate]
  rw [Tariff.tail_length _ _ _ (layer_length _)]
  rfl

private theorem familySchedule (h : Nat) (f : TerminalDraw.Family) (t : Nat) :
    Tariff.family (4+h) (stage f) t =
      coreCosts h f (Tariff.atTargets (stage f) t) ++ targetsCosts f t := by
  have fam : Tariff.family (4+h) (stage f) t =
      Tariff.gadget (4+h) (stage f) (stageLayers f) (memberBits f) t := by cases f <;> rfl
  have width : 4+h+10+memberBits f = 4+High h (memberBits f) := by unfold High; lia
  have last : log2Ceil ((stageLayers f).getLast?.getD []).length = Nat.clog 2 f.live := by
    rw [stage_width]; cases f <;> decide
  rw [fam,coreCosts,←native_layers]
  simp only [Tariff.gadget,nativeLayers,Tariff.tail_map,width,last,startBits,targetsCosts,
    Nat.add_sub_cancel_left,List.append_assoc]
  congr 1
  congr 1
  apply congrArg₂ List.append
  · apply congrArg (fun u => Tariff.withTail _ u _)
    funext r x
    rcases x with ⟨layer,i⟩
    dsimp only
    split <;> rfl
  · split <;> rfl

theorem coreBill {h T t hT} (le : T ≤ rawError t) (f hp g carry) :
    Meter.Bill (familyCoreSpecAll T hT (h:=h) f hp g carry) (coreCosts h f t) := by
  unfold coreCosts
  simp only [List.append_assoc,List.singleton_append]
  unfold familyCoreSpecAll
  refine Meter.seq (Fits.draws (startBits h f)) (by simp) (Meter.noMoves (noMoves_sampleN _)) ?_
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
    Meter.Rate ((localSpec% Gadget targetsSpec) T hT p f c P) t := by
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
    targetLead f T ≤ rawError (Tariff.atTargets f t) := by
  unfold targetLead Tariff.atTargets
  split
  · exact le
  · exact zero_le

theorem fixedFamilyBill {h T t hT} (le : T ≤ rawError t) (hp f g carry) :
    Meter.Bill (fixedGadgetSpecAll T hT (h:=h) hp f g carry) (Tariff.family (4+h) (stage f) t) := by
  unfold fixedGadgetSpecAll
  meter_cast
  rw [familySchedule h f t]
  refine Meter.seq (familyFitCore h f) (coreLength h f _) (coreBill (atTargets_le _ le) f hp g carry) ?_
  intro out _
  by_cases eq : stage f = .pw
  · meter_peel
    apply Meter.noMoves
    rw [eq]
    simp [readTargets]
    exact .ret _
  · rw [targetsCosts,ite_eq_right eq]
    have fit : Fits (fun _ => True) (reads 8) (readTargets (4+h) (stage f) out) := by
      unfold readTargets
      simp only [ite_eq_right eq]
      exact (Fits.reads 8).lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial
    apply Meter.rate_bill fit
    meter_peel
    apply targetsRate le

theorem familyBill {T t hT} (le : T ≤ rawError t) (n : Verifier.Subject) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 53) (d base f pending) :
    Meter.Bill (gadgetSpec T hT n (h:=h) he hp d base f pending) (Tariff.family n.depth (stage f) t) := by
  unfold gadgetSpec
  meter_peel
  rw [show Tariff.family n.depth (stage f) t=Tariff.family (4+h) (stage f) t from congrArg (fun p => Tariff.family p (stage f) t) he]
  meter_winner <;> apply fixedFamilyBill le hp

end
end MldsaGkr.Proof.Protocol

