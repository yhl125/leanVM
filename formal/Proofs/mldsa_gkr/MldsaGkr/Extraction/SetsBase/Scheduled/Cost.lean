import MldsaGkr.Extraction.SetsBase.Cost
import MldsaGkr.Soundness.SetsRom.Nonce

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM LeanVM.RpmVcv LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash MldsaGkr.Verifier

theorem inner_permCost (p : Params) (hp : Wide p) {n : Nat}
    (tag : Verifier.Sets.validCount (variant p hp) n) (z : Digest × Proof) :
    Common.QueryCostAtMost (Soundness.SetsRom.familyVerifier p hp n z) hashBlocks
      (Soundness.SetsRom.QV p hp (depth n) * 4) := by
  have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
  have hw := widths_of_fits (Soundness.SetsRom.full_fits p hp tag z.1) (WhirExt.Sets.widthsLE p hp ok)
  exact isWeightBound_of_isTotalQueryBound hashBlocks 4 (Soundness.SetsRom.queryBound p hp tag z)
    (allQ_verifier4 p hp _ z hw (Verifier.Sets.program_rows _ n z.1))

end MldsaGkr.Extraction.SetsBase.Scheduled
