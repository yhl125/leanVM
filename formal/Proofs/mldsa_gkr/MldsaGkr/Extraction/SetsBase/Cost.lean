import MldsaGkr.Extraction.Cost
import MldsaGkr.WhirExt.Sets.Geometry

namespace MldsaGkr.Extraction.SetsBase
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open LeanVM LeanVM.RpmVcv LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash MldsaGkr.Verifier OracleComp OracleSpec

theorem allQ_verifier4 (p : Params) (hp : Wide p) (P : VerifierProgram Bool) (z : Digest × Proof)
    (hw : WidthsLE 64 P) (hr : Rows (fun _ ↦ True) P) :
    AllQueriesSatisfy (verifierComp (Proof.Rom.Sets.innerSeed p hp z.1) P z.2) Short4 := by
  delta verifierComp Compile.Rom.verify
  refine allQueriesSatisfy_bind (oa := (Proof.Rom.Sets.innerSeed p hp z.1).run callKeccak256 callKeccakF1600)
    ?_ fun seed ↦ ?_
  · delta Proof.Rom.Sets.innerSeed Seed.run
    generalize Proof.Sets.Verify.iv p hp = iv
    simp only [Seed.hsRun, pure_bind]
    exact (allQueriesSatisfy_query_iff (spec := KeccakCalls)
      (.inr (seedInput iv z.1)) Short4).mpr (by decide : 1 ≤ 4)
  · delta runProofWithHash
    refine allQueriesSatisfy_bind (allQ_run4 _ _ hw hr (fun _ h ↦ by simp at h)) fun o ↦ ?_
    rcases o with _ | ⟨_ | _, _⟩ <;> exact allQueriesSatisfy_pure _ _

end MldsaGkr.Extraction.SetsBase
