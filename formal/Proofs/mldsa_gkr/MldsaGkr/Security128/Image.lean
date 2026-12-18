import MldsaGkr.Security128.Splice
import LeanVM.Guest.Batch.Prog

/-! The fixed image is the complete padded list of words. The caller must
    identify the image and ordered operands of the particular execution. -/
namespace MldsaGkr.Security128
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.Guest LeanVM.Guest.Batch

theorem ordered_slots (cs : List ChildClaims) (x : E) :
    cellsBeforeChallenge cs = padToRate [gpow cs.length] ++ cs.flatMap (fun c =>
      padToRate (digestCells c.publicInput ++
        (c.freshClaim.bytecodePoint ++ [c.freshClaim.bytecodeValue]) ++
        (c.carriedClaim.bytecodePoint ++ [c.carriedClaim.bytecodeValue]))) ∧
    batchedClaim cs (lambdaPowers x cs.length) =
      sumE (List.zipWith (fun c i =>
        x^(2*i) * c.freshClaim.bytecodeValue + x^(2*i+1) * c.carriedClaim.bytecodeValue)
        cs (List.range cs.length)) := by
  refine ⟨rfl,?_⟩
  simp only [batchedClaim, lambdaPowers, List.zipWith_map_right]

/-- The same cells, acceptance and final deferred value. The image is an
    argument fixed before the transcript, including all padding words. -/
theorem pinned_output {image : List K} {cs : List ChildClaims} {h : BatchingHints}
    (ok : BatchChecks (Nat.log2 image.length) cs h) :
    Id.run (runProofWithHash keccak256 keccakF1600 (boundedBatchingProgram 17 image) batchSeed
        (B1.streamBytes (batchingStream cs h))) = true ↔
      ∃ d, batch (Nat.log2 image.length) cs h = some d ∧
        2 ^ d.bytecodePoint.length = image.length ∧
        multilinearEval (image.map ofK) d.bytecodePoint = d.bytecodeValue := by
  have hn : cs.length < 17 := Nat.lt_succ_of_le ok.1
  rw [runProof_batchAny (by decide) hn ok.2.2 ok.2.1]
  simp only [batch_eq_some_iff, ok, true_and, BytecodeClaim.Holds]

theorem pinned_children {image : List K} {cs : List ChildClaims} {h : BatchingHints}
    {d : BytecodeClaim} (output : batch (Nat.log2 image.length) cs h = some d)
    (root : d.Holds image) :
    (∀ c ∈ cs, c.freshClaim.Holds image ∧ c.carriedClaim.Holds image) ∨ BatchBad image cs h := by
  obtain ⟨ok,core⟩ := batch_eq_some_iff.mp output
  exact batch_sound core root ok.2.2

end MldsaGkr.Security128
