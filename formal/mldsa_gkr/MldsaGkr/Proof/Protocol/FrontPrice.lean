import MldsaGkr.Proof.Protocol.FrontLengths
import MldsaGkr.Proof.Protocol.KeccakMiddlePrice
import MldsaGkr.Proof.Protocol.PrefixPrice
import MldsaGkr.Proof.Protocol.LinearPrice

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction MldsaGkr.Bridge.StatementTree
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

private def familyFees (p : Nat) (fs : List TerminalDraw.Family) := fs.flatMap (fun f => Tariff.family p (stage f))
private def familySteps (p : Nat) (fs : List TerminalDraw.Family) := fs.flatMap (fun f => familyOps p (stage f))
private def pairFees (p fee : Nat) := Tariff.copies (oodOps p) fee ++ Tariff.product p
private def rowFees (p : Nat) := Tariff.row p ++ Tariff.keccak p
private def dataFees (p fee : Nat) := pairFees p fee ++ (rowFees p ++ familyFees p families)
def coverFees (p fee : Nat) := dataFees p fee ++ Tariff.linear p
theorem coverFees_stages (p fee : Nat) : coverFees p fee =
    Tariff.copies (oodOps p) fee ++ Tariff.product p ++ Tariff.row p ++ Tariff.keccak p ++
      Tariff.family p .eightButterflies ++ Tariff.family p .fourButterflies ++ Tariff.family p .oneButterfly ++
      Tariff.family p .pw ++ Tariff.linear p := by
  simp only [coverFees,dataFees,pairFees,rowFees,familyFees,families,stage,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

private def pairSteps (p : Nat) := oodOps p ++ productPlan p
private def rowSteps (p : Nat) := rowOps p ++ keccakOps p
private def dataSteps (p : Nat) := pairSteps p ++ (rowSteps p ++ familySteps p families)
def coverSteps (p : Nat) := dataSteps p ++ linearOps p
theorem reduce_cover (p : Nat) : reduceOps p = coverSteps p ++ ringOps ++ ringOps := by
  simp [reduceOps,coverSteps,dataSteps,pairSteps,rowSteps,familySteps,families,stage,List.append_assoc]

private theorem lengths {p : Nat} (lo : 4≤p) (fee : Nat) :
    (pairFees p fee).length=(pairSteps p).length ∧ (rowFees p).length=(rowSteps p).length ∧
    (dataFees p fee).length=(dataSteps p).length := by
  simp [dataFees,pairFees,rowFees,familyFees,
    dataSteps,pairSteps,rowSteps,familySteps,Tariff.copies,List.length_flatMap,
    row_len,product_len,keccak_len lo,family_len]

private theorem pairFit (p : Nat) : Fits (fun _ => True) (pairSteps p)
    (do let o ← oodFrag p; let out ← productFrag p; return (o,out)) :=
  (oodFit p).seq fun _ _ => (productFit p).lastSeq fun _ _ => Fits.pure _ trivial

private theorem rowPairFit (p : Nat) (β cs) : Fits (fun _ => True) (rowSteps p) (rowKeccak p β cs) :=
  (rowFit ..).seq fun _ _ => (keccakFit p).lastSeq fun _ _ => Fits.pure _ trivial

private theorem dataFit (p : Nat) (lo : 4≤p) : Fits (fun _ => True) (dataSteps p) (frontData p) := by
  unfold frontData dataSteps
  refine (pairFit p).seq ?_
  rintro ⟨o,β,cs⟩ _
  refine (rowPairFit p β cs).seq ?_
  rintro ⟨os,k⟩ _
  exact (mapFit (fun f => gadgetFit p lo (stage f)) families).lastSeq fun _ _ => Fits.pure _ trivial

theorem coverFit (n p : Nat) (lo : 4≤p) (d) : Fits (fun _ => True) (coverSteps p) (toRingA n p d) := by
  unfold toRingA coverSteps
  refine (dataFit p lo).seq ?_
  rintro ⟨o,os,k,vs⟩ _
  exact (linearFit n p d os k vs).lastSeq fun ⟨_,_⟩ _ => Fits.pure _ trivial

private theorem rowPairBill (n : Verifier.Subject) (hp : n.depth ≤ 53) (d base β cs shape) :
    Meter.Bill (rowKeccakSpec n hp d base β cs shape) (rowFees n.depth) := by
  unfold rowKeccakSpec rowFees
  refine Meter.seq (rowFit ..) (row_len _) ?_ ?_
  · meter_peel
    apply rowBill
  · intro os _
    apply Meter.noTail
    · meter_peel
      apply framedKeccakBill
    · exact fun _ => .ret _

private theorem familyInputsBill (n : Verifier.Subject) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 53) (d base fs keep) :
    Meter.Bill (familyInputsSpec n (h:=h) he (by lia) d base fs keep) (familyFees n.depth fs) := by
  induction fs generalizing keep with
  | nil => exact Meter.noMoves (.ret _)
  | cons f fs ih =>
    unfold familyInputsSpec
    dsimp only []
    meter_cast
    refine Meter.seq (gadgetFit n.depth (by lia) (stage f)) (family_len _ _) ?_ ?_
    · meter_peel
      exact familyBill n he (by lia) ..
    · rintro ⟨c,vs⟩ _
      apply Meter.noTail
      · meter_peel
        apply ih
      · exact fun _ => .ret _

private theorem dataBill (n : Verifier.Subject) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 53)
    (d) {entry} (O : OodStep n d entry) {fee} (rate : Meter.Rate O fee) :
    Meter.Bill (frontDataWith n (h:=h) he hp d O) (dataFees n.depth fee) := by
  have lo : 4 ≤ n.depth := by lia
  unfold frontDataWith dataFees
  refine Meter.seq (pairFit n.depth) (lengths lo fee).1 ?_ ?_
  · apply Meter.retOK
    exact oodProductBill _ _ _ _ rate
  · rintro ⟨o,β,cs⟩ _
    dsimp only []
    meter_split
    · intro shape
      refine Meter.seq (rowPairFit n.depth β cs) (lengths lo fee).2.1 ?_ ?_
      · meter_peel
        apply Meter.casesPre
        intro base
        meter_peel
        meter_peel
        apply Meter.retOK
        apply rowPairBill
      · rintro ⟨os,k⟩ _
        apply Meter.noTail
        · meter_peel
          apply Meter.casesPre
          intro base
          meter_peel
          meter_peel
          apply Meter.retOK
          apply familyInputsBill _ he hp
        · exact fun _ => .ret _
    · intro _
      meter_peel
      exact Meter.dead

theorem coverBill (n : Verifier.Subject) {h} (he : n.depth = 4+h) (hp : 4+h ≤ 53)
    (d) {entry} (O : OodStep n d entry) {fee} (rate : Meter.Rate O fee) :
    Meter.Bill (coverageWith n (h:=h) he hp d O) (coverFees n.depth fee) := by
  have lo : 4 ≤ n.depth := by lia
  unfold coverageWith coverFees
  refine Meter.seq (dataFit n.depth (by lia)) (lengths lo fee).2.2 ?_ ?_
  · apply Meter.retOK
    exact dataBill n he hp d O rate
  · rintro ⟨o,os,k,vs⟩ _
    dsimp only []
    meter_split
    · rintro ⟨ho,hk,hv⟩
      apply Meter.noTail
      · meter_peel
        apply Meter.casesPre
        intro base
        meter_peel
        meter_peel
        apply linearBill
      · exact fun ⟨_,_⟩ => .ret _
    · intro _
      meter_peel
      exact Meter.dead

theorem coverLength {p fee : Nat} (lo : 4≤p) : (coverFees p fee).length = (coverSteps p).length := by
  simp only [coverFees,coverSteps,List.length_append,(lengths lo fee).2.2,linear_len]

end
end MldsaGkr.Proof.Protocol
