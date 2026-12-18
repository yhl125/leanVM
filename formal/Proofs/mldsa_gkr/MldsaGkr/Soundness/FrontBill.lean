import MldsaGkr.Soundness.Certificate
import MldsaGkr.Proof.Protocol.FrontPrice

namespace MldsaGkr
open MldsaGkr.Proof MldsaGkr.Verifier MldsaGkr.Proof.Protocol
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Protocol.Whir.Sound
open scoped ENNReal
noncomputable section

def rootFee (p b : Nat) := b.choose 2 * (16+p)
def pairCosts (_ : Nat) := Tariff.copies ringOps 0 ++ Tariff.copies ringOps 0
def initialOps (p : Nat) : List Op := reads 4 ++ [.commit (p+11) 64]
def frontCosts (p b : Nat) := List.replicate 5 (rootFee p b) ++ coverFees p (5720*2^p) (6*b) ++ pairCosts b

theorem initialFit {n s} (hs : Checked (depth n) s) :
    Fits (fun _ => True) (initialOps (depth n)) (initial n s) := by
  unfold initial initialOps
  rw [root_code hs]
  have fit : Fits (fun _ => True) (reads 4) (shapeFrag n (depth n)) := by
    unfold shapeFrag
    exact (Fits.reads _).lastSeq fun _ _ => (Fits.check _).weakening fun _ _ => trivial
  exact (Fits.check _).seq fun _ _ => fit.seq fun _ _ => commitFit _ _

theorem initialRate (n s hs) : Meter.Rate (initialSpec n s hs) (rootFee (depth n) s.ℓ₀) := by
  unfold initialSpec
  apply Meter.uniform (Meter.noMoves (Opening.Priced.checkNoMove _))
  intro _ _ _
  apply Meter.uniform (Meter.runReadsSucc _ _ _ _ _ zero_le)
  intro _ _ _
  apply Meter.uniform (Meter.noMoves (Opening.Priced.checkNoMove _))
  intro _ _ _
  repeat meter_cast
  exact Meter.commit le_rfl

theorem outOfDomain_rate (n hh s hs d) : Meter.Rate (initialOod n hh s hs d) (5720*2^depth n) := by
  unfold initialOod
  dsimp only
  meter_peel
  apply Meter.casesPre
  intro H
  split
  · meter_peel
    apply Meter.anchored
    unfold oodSpec
    apply Meter.congr
    apply Meter.mono
    apply Meter.uniform (Meter.noMoves (noMoves_sampleN _))
    intro _ _ _
    exact Meter.noTail (Meter.read _ le_rfl) fun _ => .ret _
  · meter_peel
    exact Meter.dead

theorem ring_bill {n hh s d} (hs : Checked (depth n) s) (H ra rb sa sb o lr kr) :
    Meter.Bill (ring_pair (n:=n) (hh:=hh) (d:=d) hs H ra rb sa sb o lr kr) (pairCosts s.ℓ₀) := by
  apply Meter.noMoves
  unfold ringClaims ringAFrag ringBFrag
  simp only [ringSwitch_eq_result,VerifierProgram.bind_eq]
  exact ((noMoves_sampleN _).bind (fun _ => .ret _)).bind fun _ =>
    ((noMoves_sampleN _).bind (fun _ => .ret _)).bind fun _ => .ret _

theorem join_bill {n hh s} (hs : Checked (depth n) s) (d : Verifier.Digest) (v) :
    Meter.Bill (joinSpec (hh:=hh) hs d v) (pairCosts s.ℓ₀) := by
  rcases v with ⟨o,ra,sa,rb,sb⟩
  unfold joinSpec
  dsimp only
  split
  · meter_peel
    apply Meter.casesPre
    intro H
    meter_peel
    meter_peel
    apply Meter.congr
    apply ring_bill
  · meter_peel
    exact Meter.dead

theorem front_bill {n hh s d} (hs : Checked (depth n) s) :
    Meter.Bill (frontSpec hh hs d) (frontCosts (depth n) s.ℓ₀) := by
  have lo := depth_ge n
  let fit := (initialFit hs).seq fun _ _ => coverFit n (depth n) lo d
  unfold frontSpec frontCosts
  meter_peel
  apply Meter.anchored
  apply Meter.congr
  apply Meter.seq fit
  · simp only [List.length_append,List.length_replicate,coverLength lo]
    rfl
  · apply Meter.prefixRate (initialFit hs) (initialRate ..)
    intro _ _
    apply coverBill le_rfl
    exact outOfDomain_rate ..
  · intro v _
    exact join_bill hs d v

end
end MldsaGkr
