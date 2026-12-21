import MldsaGkr.Extraction.Transfer
import MldsaGkr.Proof.Rom.Sets.Queries

namespace MldsaGkr.Extraction.SetsBase
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open LeanVM LeanVM.RpmVcv LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.KeccakHash MldsaGkr.Verifier

theorem duplexP_innerSeed (p : Params) (hp : Wide p) (d : Digest) (h : List KeccakState) :
    DuplexP ((Proof.Rom.Sets.innerSeed p hp d).run callKeccak256 callKeccakF1600) h fun seed h' ↦ seed ∈ h' := by
  delta Proof.Rom.Sets.innerSeed Seed.run
  generalize Proof.Sets.Verify.iv p hp = iv
  simp only [Seed.hsRun, pure_bind]
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _, fun _ ↦ List.mem_cons_self⟩

end MldsaGkr.Extraction.SetsBase
