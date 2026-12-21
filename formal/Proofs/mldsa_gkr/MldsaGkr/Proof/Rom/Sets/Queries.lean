import MldsaGkr.Soundness.SetsRom.Queries
import MldsaGkr.Proof.Rom.Queries

namespace MldsaGkr.Proof.Rom.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.KeccakHash OracleComp OracleSpec

variable (p : Params) (hp : Wide p)

noncomputable abbrev replay (n d : Nat) (z : Verifier.Digest × Proof) (ℓ : Log) :=
  Compile.Rom.verify (lookH ℓ) (lookF ℓ) (innerSeed p hp z.1)
    (Verifier.Sets.innerProgram (variant p hp) n d z.1) z.2

noncomputable abbrev history (n d : Nat) (z : Verifier.Digest × Proof) (ℓ : Log) :=
  extractedHistory (lookH ℓ) (lookF ℓ) (innerSeed p hp z.1)
    (Verifier.Sets.innerProgram (variant p hp) n d z.1) z.2

noncomputable abbrev familyVerifier (n d : Nat) :=
  verifierFam (innerSeeds p hp n d) (Verifier.Sets.innerAnyProgram (variant p hp) n d)

theorem fixed_family {n d : Nat} (ok : validSize n d = true) :
    familyVerifier p hp n d = Soundness.SetsRom.familyVerifier p hp n := by
  funext z
  rw [familyVerifier, verifierFam_inner, ← Soundness.SetsRom.fixed_table_program p hp ok]
  rfl

end MldsaGkr.Proof.Rom.Sets
