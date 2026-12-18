import MldsaGkr.Extraction.Correctness
import MldsaGkr.Extraction.Rounds
import MldsaGkr.Soundness.FixedTable

namespace MldsaGkr.Extraction.Scheduled

open MldsaGkr.Bridge.StatementTree (Count Record)
open MldsaGkr.Verifier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.KeccakHash LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem legacy_tag (n : Count) : validCount n.val :=
  (sizeGuard_iff _).mpr ⟨n.positive, n.bounded.trans (by decide)⟩

theorem fixed_family (n : Count) :
    MldsaGkr.familyVerifier n.val (scheduleFor n.val) = Proof.Rom.familyVerifier n.val n.depth := by
  rw [scheduleFor, ite_eq_left (legacy_tag n).2]
  exact reference_family n

theorem fixed_extractor {p : ℕ} (lo : 4 ≤ p) (hi : p ≤ 12) (D : ExactDecoder) (dg H keys F π) :
    extractIn D p dg H keys F π = Extraction.extractIn D p dg H keys F π := by
  simp only [extractIn, Extraction.extractIn, extractorReplayI, Extraction.extractorReplayI,
    replayUpToI, Extraction.replayUpToI, skeleton_eq lo (by omega), decWhirCut,
    config_matches_stock_ladder lo (by omega),
    Option.bind_some, WhirExt.decWhirCutS, mOff, Extraction.mOff, front_eq lo (by omega),
    innerKnown, Extraction.innerKnown, fixed_table_codes lo hi]
  rfl

theorem fixed_good (n : Count) (dg o) :
    GoodOut n.val dg o ↔ Extraction.GoodOut n dg o := by
  have hs (q : Column (16+n.depth)) : stackOf n n.depth q = some (sized n.val (stackWords q)) :=
    stackOf_generic n.val q
  simp only [GoodOut, Extraction.GoodOut, hs, Option.some.injEq, exists_and_left, exists_eq_left',
      good_on_tag (legacy_tag n).2]

end MldsaGkr.Extraction.Scheduled
