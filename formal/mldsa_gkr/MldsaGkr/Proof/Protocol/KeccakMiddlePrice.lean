import MldsaGkr.Proof.Protocol.KeccakLayerPrice
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

private def slotFees := Tariff.copies (rounds 2 qkeccakSlotBits) 2
private def inputFees := Tariff.copies (rounds 2 4) 2 ++ slotFees ++ List.replicate kBits 0
private def middleFees (P : Nat) := (List.replicate keccakDepth (Tariff.fixedLayer (P+1) keccakLocalBits)).flatten ++
  (slotFees ++ 0::inputFees)
private def gkrFees (P : Nat) := List.replicate 1 0 ++ List.replicate 5 0 ++ 0::middleFees P

macro "price_dead_branch" : tactic => `(tactic|
  first
  | meter_split
    on_goal 2 => intro _; meter_peel; exact Meter.dead
    intro _)

macro "price_quadratic_open" : tactic => `(tactic|
  first
  | meter_peel
    meter_peel
    apply Meter.noTail
    · meter_peel
      apply krPlainRate
      · exact Or.inl rfl
      · simp [errRaw]
    · exact fun _ => .ret _)

variable {β : Type} [Finite β] {C : List Ev → Set β} {ε : ℝ≥0∞}

theorem krInputBill (hs : Stable C) (hc R qk P c shape outs hT h2) :
    Meter.Bill (inputSpec (L₀:=1) (εmax:=ε) (T:=0) hs hc R qk P c shape outs hT h2) inputFees := by
  unfold inputSpec inputFees
  rw [List.append_assoc]
  have fit := sumcheckFit 3 (by decide) (by decide) c.value (List.replicate 4 none)
  simp only [List.length_replicate] at fit
  refine Meter.prefixRate fit ?_ ?_
  · meter_peel
    apply krPlainRate
    · exact Or.inl rfl
    · simp [errRaw]
  · intro y len
    meter_choose len
    refine Meter.prefixRate (keccakOpenFit (P+4) c 0 keccakSegments y.2) ?_ ?_
    · price_quadratic_open
    · intro x _
      price_dead_branch
      apply Meter.zeroBill
      apply Meter.noTail
      · meter_peel
        apply doomReadsRate
        exact zero_le
      · exact fun _ => (Opening.Priced.checkNoMove _).bind fun _ => .ret _

theorem krMiddleBill (hst : Stable C) (hc R qk P) {inst segment lane : List E} (output hi hs hl v hT h46 h3) :
    Meter.Bill (midSpec (L₀:=1) (εmax:=ε) (T:=0) (inst:=inst) (segment:=segment) (lanesPt:=lane)
      hst hc R qk P output hi hs hl v hT h46 h3) (middleFees P) := by
  unfold midSpec middleFees
  let first := firstClaim inst segment lane output v
  have len : first.point.length=P+1 := (firstClaim_shape v hi hs).2.1
  have fit := keccakLayersFit (P+4) (List.range keccakDepth) first
  rw [List.length_range,len] at fit
  refine Meter.seq fit ?_ ?_ ?_
  · simp [List.length_flatten,krLayerLength]
  · meter_peel
    apply krLayersBill
  · intro c _
    price_dead_branch
    refine Meter.prefixRate (keccakOpenFit (P+4) first 1 (keccakSegments-1) v) ?_ ?_
    · price_quadratic_open
    · intro x _
      price_dead_branch
      refine Meter.seq (xs:=[0]) Fits.scalar rfl ?_ ?_
      · apply Meter.rate_bill (n:=0) Fits.scalar
        meter_peel
        exact Meter.read _ zero_le
      intro word _
      apply Meter.preCheck
      intro _ _
      meter_peel
      apply krInputBill

theorem krGkrBill (hst : Stable C) (hc R qk P) {inst output : List E} (hi ho hT h46 h3) :
    Meter.Bill (KeccakGkr.gkrSpec (L₀:=1) (εmax:=ε) (T:=0) (inst:=inst) (output:=output)
      hst hc R qk P hi ho hT h46 h3) (gkrFees P) := by
  unfold KeccakGkr.gkrSpec gkrFees
  meter_peel
  meter_peel
  refine Meter.seq (xs:=List.replicate 1 0) (Fits.draws 1) rfl (Meter.noMoves (noMoves_sampleN _)) ?_
  intro seg hs
  meter_choose hs
  refine Meter.seq (xs:=List.replicate 5 0) (Fits.draws 5) rfl (Meter.noMoves (noMoves_sampleN _)) ?_
  intro lane hl
  meter_choose hl
  apply Meter.preRead zero_le
  intro v
  apply krMiddleBill

theorem keccakBill (n : Verifier.Subject) (H R ht) :
    Meter.Bill (Keccak.keccakSpec n H R 0 ht) (Tariff.keccak n.depth) := by
  have schedule : Tariff.keccak n.depth = Keccak.height n :: (List.replicate (Keccak.height n) 0 ++
      (List.replicate 25 6 ++ gkrFees (n.depth+3))) := by
    change Tariff.keccak n.depth = (n.depth+7) :: (List.replicate (n.depth+7) 0 ++ (List.replicate 25 6 ++ gkrFees (n.depth+3)))
    simp only [Tariff.keccak,gkrFees,middleFees,slotFees,inputFees,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [show n.depth+7-4+keccakSegmentBits = n.depth+3+1 by change n.depth+7-4+1 = _; lia]
    rfl
  rw [schedule]
  unfold Keccak.keccakSpec
  apply Meter.preWork
  · simp [errRaw]
  intro _
  refine Meter.seq (Fits.draws (Keccak.height n)) (by simp) (Meter.noMoves (noMoves_sampleN _)) ?_
  intro inst hi
  meter_choose hi
  refine Meter.prefixRate (Fits.reads 25) ?_ ?_
  · meter_peel
    apply doomReadsRate
    simp [errRaw]
  · intro out ho
    meter_choose ho
    apply Meter.noTail
    · meter_peel
      apply krGkrBill
    · rintro ⟨mids,pt,slices⟩
      dsimp only []
      split <;> first | exact .ret _ | exact .fail

theorem framedKeccakBill (n : Verifier.Subject)
    (H d R ht) : Meter.Bill (Keccak.keccakSpec_framed n H d R 0 ht) (Tariff.keccak n.depth) := by
  unfold Keccak.keccakSpec_framed
  meter_peel
  meter_peel
  apply keccakBill

end
end MldsaGkr.Proof.Protocol

