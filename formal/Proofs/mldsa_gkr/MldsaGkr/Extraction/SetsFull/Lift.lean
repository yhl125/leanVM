import MldsaGkr.Extraction.Lift
import MldsaGkr.Extraction.SetsFull.Correctness
import MldsaGkr.Extraction.SetsBase.Rounds
import MldsaGkr.Soundness.SetsFull.FixedTable

namespace MldsaGkr.Extraction.SetsFull.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.Protocol.Rom LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

theorem legacy_tag (n : Count) : Verifier.Sets.validCount (variant p hp) n.val :=
  Soundness.SetsFull.reference_tag p hp n

theorem fixed_family (n : Count) :
    Soundness.SetsRom.familyVerifier p hp n.val = Proof.Rom.Sets.familyVerifier p hp n.val n.depth :=
  Soundness.SetsFull.reference_family p hp n

theorem fixed_extractor {d : ℕ} (lo : 4 ≤ d) (hi : d ≤ 12) (D : ExactDecoder) (dg H keys F π) :
    SetsBase.Scheduled.extractIn p hp D d dg H keys F π = SetsBase.extractIn p hp D d dg H keys F π := by
  have cap : d ≤ 13 := by omega
  simp only [SetsBase.Scheduled.extractIn, SetsBase.extractIn, SetsBase.Scheduled.extractorReplayI,
    SetsBase.extractorReplayI, SetsBase.Scheduled.replayUpToI, SetsBase.replayUpToI,
    SetsBase.Scheduled.skeleton_eq p hp lo cap, decWhirCut, SetsBase.Scheduled.stock_ladder p hp lo cap,
    Option.bind_some, WhirExt.decWhirCutS, SetsBase.Scheduled.mOff, SetsBase.mOff,
    SetsBase.Scheduled.front_eq p hp lo cap, SetsBase.Scheduled.innerKnown, SetsBase.innerKnown,
    show 16+(d+1) = 17+d by omega]
  rfl

theorem fixed_good (n : Count) (dg o) :
    SetsBase.Scheduled.GoodOut p n.val dg o ↔ SetsBase.GoodOut p n dg o := by
  simp only [SetsBase.Scheduled.GoodOut, SetsBase.GoodOut, Soundness.SetsRom.stackOf_generic,
    Option.some.injEq, exists_and_left, exists_eq_left']

end MldsaGkr.Extraction.SetsFull.Scheduled
