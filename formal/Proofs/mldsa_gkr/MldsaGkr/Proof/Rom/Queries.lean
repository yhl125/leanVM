import MldsaGkr.Soundness.Queries

namespace MldsaGkr.Proof.Rom
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec VerifierProgram

noncomputable abbrev replay (n p : Nat) (z : Verifier.Digest × Proof) (ℓ : Log) :=
  Compile.Rom.verify (lookH ℓ) (lookF ℓ) (innerSeed z.1) (innerProgram n p z.1) z.2

/-- The suffix past the digest root, extracted from the complete experiment log. -/
noncomputable abbrev history (n p : Nat) (z : Verifier.Digest × Proof) (ℓ : Log) :=
  extractedHistory (lookH ℓ) (lookF ℓ) (innerSeed z.1) (innerProgram n p z.1) z.2

noncomputable abbrev familyVerifier (n p : Nat) := verifierFam (innerSeeds n p) (innerAnyProgram n p)

end MldsaGkr.Proof.Rom
