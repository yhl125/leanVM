import LeanVM.Guest.Batch.Rpm

/-! Stock batching stream for the fixed padded image. M is a strict bound. -/
namespace MldsaGkr.Security128

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Node LeanVM.RpmVcv LeanVM.Guest LeanVM.Guest.Batch OracleComp OracleSpec
open scoped ENNReal

theorem splice_lambda {G : List E} {m : ℕ} (h : m ≤ 16)
    (len : G.length = 2*m) (bad : ∃ g ∈ G, g ≠ 0) :
    {c | ¬ dot (flat2 (lambdaPowers c m)) G ≠ 0}.ncard ≤ 31 :=
  (lam_bad_card len bad).trans (by omega)

theorem splice_round {v : ℕ} {f : List E → E} (hf : QuadraticIn v f) {claim : E}
    {pre : List E} (hl : pre.length < v) (g : E × E) (hc : claim ≠ cubeSum v f pre) :
    {r | ¬ sumcheckRoundPolynomial claim g r ≠ cubeSum v f (pre ++ [r])}.ncard ≤ 2 :=
  round_bad hf hl g hc

theorem splice_cost {image : List K} (dim : Nat.log2 image.length ≤ 34) :
    batchingQueryBound image 17 ≤ 512 ∧ 31 + 2 * Nat.log2 image.length ≤ 99 := by
  refine ⟨?_,by omega⟩
  unfold batchingQueryBound
  generalize Nat.log2 image.length = v at *
  interval_cases v <;> decide +kernel

abbrev BatchAdversary :=
  OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) (Unit × Proof)

noncomputable def spliceBad (image : List K) (B : BatchAdversary) :=
  Pr{let z ← runAdversaryThen B (verifierFam batchSeeds (boundedBatchingProgram 17 image))}[
    z.1.2 = true ∧ StreamChildClaimFalse image 17 z.1.1.2]

/-- The full-log theorem even takes the maximum of the per-message costs.
    We allow their sum when combining the three logs. -/
theorem splice_rpm {image : List K} (pad : image.length = 2 ^ Nat.log2 image.length)
    {B : BatchAdversary} {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    let v := batchingQueryBound image 17
    spliceBad image B ≤ ((Q+v : ℕ) : ℝ≥0∞) * batchε 17 +
      (((Q+v)*(Q+v+1) : ℕ) : ℝ≥0∞) / 2^255 + rpmError (Q+v*2^32) := by
  obtain ⟨A,hA,h⟩ := rpmRun_le_det hB (verifierFam batchSeeds (boundedBatchingProgram 17 image))
    (fun z => z.2 = true ∧ StreamChildClaimFalse image 17 z.1.2)
  have h' := batch_rpm pad (show 17 ≤ 2^64 - 1 by decide) A Q hA
  rw [failBound_batchSeeds] at h'
  exact h.trans h'

end MldsaGkr.Security128
