import MldsaGkr.Proof.Protocol.KeccakLayerPrice
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

private def openFees (P t : Nat) := Tariff.copies (rounds 2 (P+4+qkeccakSlotBits)) 2 ++ List.replicate kBits t
private def middleFees (P t : Nat) := (List.replicate keccakDepth (Tariff.keccakLayer (P+1))).flatten ++
  (0 :: openFees P t)
private def gkrFees (P t : Nat) := List.replicate keccakSegmentBits 0 ++ 2 :: middleFees P t

macro "price_dead_branch" : tactic => `(tactic|
  first
  | meter_split
    on_goal 2 => intro _; meter_peel; exact Meter.dead
    intro _)

variable {β : Type} [Finite β] {C : List Ev → Set β} {ε : ℝ≥0∞}

theorem krOpenBill {T t} (le : T ≤ rawError t) (hs : Stable C) (hc R qk P) {claim : KeccakClaim} {inst : List E}
    (shape first hi v inputs gamma hT h2) :
    Meter.Bill (openSpec (L₀:=1) (εmax:=ε) (T:=T) (claim:=claim) (inst:=inst)
      hs hc R qk P shape first hi v inputs gamma hT h2) (openFees P t) := by
  unfold openSpec openFees
  have fit := sumcheckFit 3 (by decide) (by decide) (claim.value + gamma * (v + gamma * inputs.2))
    (List.replicate (P+4+qkeccakSlotBits) none)
  rw [List.length_replicate] at fit
  refine Meter.prefixRate fit ?_ ?_
  · apply krPlainRate
    · exact Or.inl rfl
    · simp [errRaw]
  · intro y len
    price_dead_branch
    apply Meter.rate_bill (Q:=fun _ => True) (Fits.reads 64 |>.lastSeq fun _ _ => (Fits.check _).lastSeq fun _ _ => Fits.pure _ trivial) (n:=t)
    apply Meter.noTail
    · meter_peel
      apply doomReadsRate
      exact le
    · exact fun _ => (Opening.Priced.checkNoMove _).bind fun _ => .ret _

theorem krMiddleBill {T t} (le : T ≤ rawError t) (hst : Stable C) (hc R qk P) {inst segment : List E} {output inputs : List E × E}
    (hi hs hw v hT h92 h3 h2) :
    Meter.Bill (midSpec (L₀:=1) (εmax:=ε) (T:=T) (inst:=inst) (segment:=segment)
      (output:=output) (inputs:=inputs) hst hc R qk P hi hs hw v hT h92 h3 h2) (middleFees P t) := by
  unfold midSpec middleFees
  let first := keccakFirstClaim inst segment output v
  have len : first.point.length=P+1 := (firstClaim_shape v hi hs hw).2.1
  have fit := keccakLayersFit (P+4) (List.range keccakDepth) first
  rw [List.length_range,len] at fit
  refine Meter.seq fit ?_ ?_ ?_
  · simp [List.length_flatten,krLayerLength]
  · meter_peel
    apply krLayersBill
  · intro c _
    price_dead_branch
    apply Meter.preSample
    intro gamma
    apply krOpenBill le

theorem krGkrBill {T t} (le : T ≤ rawError t) (hst : Stable C) (hc R qk P) {inst : List E} {output inputs : List E × E}
    (hi hw hT h92 h3 h2) :
    Meter.Bill (KeccakGkr.gkrSpec (L₀:=1) (εmax:=ε) (T:=T) (inst:=inst) (output:=output) (inputs:=inputs)
      hst hc R qk P hi hw hT h92 h3 h2) (gkrFees P t) := by
  unfold KeccakGkr.gkrSpec gkrFees
  meter_peel
  refine Meter.seq (xs:=List.replicate 1 0) (Fits.draws 1) rfl (Meter.noMoves (noMoves_sampleN _)) ?_
  intro seg hs
  meter_choose hs
  apply Meter.preRead (by simp [errRaw])
  intro v
  apply krMiddleBill le

theorem keccakBill (n : Verifier.Subject) {T} (le : T ≤ rawError (n.depth+20)) (H R ht) :
    Meter.Bill (Keccak.keccakSpec n H R T ht) (Tariff.keccak n.depth) := by
  have schedule : Tariff.keccak n.depth = (List.replicate (Keccak.height n) 0 ++
      (List.replicate 25 6 ++ (List.replicate 5 0 ++ gkrFees (n.depth+3) (n.depth+20)))) := by
    change Tariff.keccak n.depth = (List.replicate (n.depth+7) 0 ++ (List.replicate 25 6 ++ (List.replicate 5 0 ++ gkrFees (n.depth+3) (n.depth+20))))
    simp only [Tariff.keccak,gkrFees,middleFees,openFees,List.append_assoc,
      List.cons_append,List.nil_append]
    rw [show n.depth+7-4+keccakSegmentBits = n.depth+3+1 by change n.depth+7-4+1 = _; lia]
  rw [schedule]
  unfold Keccak.keccakSpec
  refine Meter.seq (Fits.draws (Keccak.height n)) (by simp) (Meter.noMoves (noMoves_sampleN _)) ?_
  intro inst hi
  meter_choose hi
  refine Meter.prefixRate (Fits.reads 25) ?_ ?_
  · meter_peel
    apply doomReadsRate
    simp [errRaw]
  · intro out ho
    meter_choose ho
    refine Meter.seq (Fits.draws 5) (by simp) (Meter.noMoves (noMoves_sampleN _)) ?_
    intro a _
    apply Meter.noTail
    · apply krGkrBill le
    · exact fun (_,_) => .ret _

theorem framedKeccakBill (n : Verifier.Subject) {T} (le : T ≤ rawError (n.depth+20))
    (H d R ht) : Meter.Bill (Keccak.keccakSpec_framed n H d R T ht) (Tariff.keccak n.depth) := by
  unfold Keccak.keccakSpec_framed
  meter_peel
  meter_peel
  apply keccakBill _ le

end
end MldsaGkr.Proof.Protocol

