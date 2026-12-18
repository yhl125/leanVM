import MldsaGkr.Extraction.Cost
import MldsaGkr.WhirExt

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem inner_permCost {n : ℕ} (tag : validCount n) (z : Digest × Proof) :
    Common.QueryCostAtMost (MldsaGkr.familyVerifier n (generated (depth n)) z) hashBlocks
      (QV (generated (depth n)) * 4) := by
  let s := generated (depth n)
  have hs : Checked (depth n) s := (profile n tag.1 tag.2).property
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; lia
  have hfit : Fits (fun _ ↦ True) (WhirExt.programOpsS s) (programG n s z.1) := (front_fits n s hs z.1).seq fun cs _ ↦ (WhirExt.openingFitS s cs).lastSeq
    fun tr _ ↦ Fits.pure (true, tr) trivial
  have hw : WidthsLE 64 (MldsaGkr.program n s z.1) := by
    apply widths_of_fits (hfit.lastSeq (fun a _ ↦ Fits.ret (Q := fun _ ↦ True) (a := a.1) trivial))
    exact WhirExt.widthsLE lo hi
  have hr : Rows (fun _ ↦ True) (MldsaGkr.program n s z.1) := by
    rw [program_eq_verifier]
    exact program_rows n s z.1
  exact isWeightBound_of_isTotalQueryBound hashBlocks 4 (queryBound n s hs z)
    (allQ_verifier4 _ z hw hr)

end MldsaGkr.Extraction.Scheduled
