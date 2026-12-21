import MldsaGkr.Proof.Protocol.KeccakMiddlePrice
import MldsaGkr.Proof.Protocol.Indexed.KeccakLayerPrice

namespace MldsaGkr.Proof.Protocol.Indexed
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Profiles (Variant layout)
open MldsaGkr.Verifier LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakGkr
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 18000

variable (P : Params) (hP : Wide P) (n : Verifier.Sets.Subject (variant P hP))

theorem keccakBill {T} (le : T ≤ rawError (n.depth+21)) (H R ht) :
    Meter.Bill (Keccak.Sets.keccakSpec P hP n H R T ht) (Tariff.keccak (variant P hP) n.depth) := by
  let k := Verifier.Sets.laneArg (variant P hP) n.depth
  have schedule : Tariff.keccak (variant P hP) n.depth =
      List.replicate (Verifier.Sets.height (variant P hP) n.toShape) 0 ++
      (List.replicate 25 6 ++ (List.replicate 5 0 ++
        (localSpec% KeccakMiddlePrice gkrFees) (k+3) (n.depth+21))) := by
    delta Tariff.keccak Verifier.Sets.height
    rw [← Verifier.Sets.lane_height]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
    rfl
  rw [schedule]
  delta Keccak.Sets.keccakSpec
  meter_cast
  refine Meter.seq (Fits.draws (Verifier.Sets.height (variant P hP) n.toShape))
    (by simp) (Meter.noMoves (noMoves_sampleN _)) ?_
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
    · meter_cast
      apply krGkrBill le
    · exact fun (_,_) => .ret _

theorem framedKeccakBill {T} (le : T ≤ rawError (n.depth+21)) (H d R ht) :
    Meter.Bill (Keccak.Sets.keccakSpec_framed P hP n H d R T ht) (Tariff.keccak (variant P hP) n.depth) := by
  delta Keccak.Sets.keccakSpec_framed
  meter_peel
  meter_peel
  apply keccakBill P hP n le

end
end MldsaGkr.Proof.Protocol.Indexed
