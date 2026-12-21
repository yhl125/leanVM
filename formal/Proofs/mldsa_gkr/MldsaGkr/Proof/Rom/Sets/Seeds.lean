import MldsaGkr.Proof.Sets.Verify
import MldsaGkr.Verifier.Sets.Family
import MldsaGkr.Proof.Rom.Seeds

namespace MldsaGkr.Proof.Rom.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open MldsaGkr.Proof.Sets (variant)
open MldsaGkr.Verifier (innerRoot innerBytes pinDigest)
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash

variable (p : Params) (hp : Wide p)

def innerSeed (d : Verifier.Digest) : Seed := ⟨[], fun _ => seedInput (Proof.Sets.Verify.iv p hp) d⟩

theorem inner_seed_injective (d d' : Verifier.Digest) (ds ds' : List Verifier.Digest)
    (h : (innerSeed p hp d).fin ds = (innerSeed p hp d').fin ds') : d = d' := by
  have eq := congrArg pdOf h
  change pdOf (seedInput (Proof.Sets.Verify.iv p hp) d) =
    pdOf (seedInput (Proof.Sets.Verify.iv p hp) d') at eq
  rw [pdOf_seedInput, pdOf_seedInput] at eq
  exact eq

def innerSeeds (_n _d : Nat) : Seeds Verifier.Digest where
  seed := innerSeed p hp
  root := innerRoot
  offs := []
  refs _ _ hl _ hi := by change _ = 0 at hl; lia
  cap0 _ _ := capOf_seedInput _ _
  inj _ _ _ _ _ _ _ _ h := inner_seed_injective p hp _ _ _ _ h

/-- The fixed reader and its digest family also agree on rejection. -/
theorem verifierFam_inner (n d : Nat) (z : Verifier.Digest × Proof) :
    verifierFam (innerSeeds p hp n d) (Verifier.Sets.innerAnyProgram (variant p hp) n d) z =
      verifierComp (innerSeed p hp z.1) (Verifier.Sets.innerProgram (variant p hp) n d z.1) z.2 := by
  change verifierComp (innerSeed p hp z.1)
    (nodeAt (Verifier.Sets.innerAnyProgram (variant p hp) n d) (innerRoot z.1)) z.2 = _
  by_cases ok : validSize n d = true
  · rw [Verifier.Sets.nodeAt_innerRoot _ ok]
  · rw [Verifier.Sets.fixed_reject _ ok]
    delta Verifier.Sets.innerAnyProgram
    rw [ite_eq_right ok]
    have reject (h : List Ev) : nodeAt .fail h = .fail := by
      cases h with
      | nil => rfl
      | cons e _ => cases e <;> rfl
    rw [reject]

theorem bytes_pinDigest (bytes : Bridge.StatementTree.Digest) : innerBytes (pinDigest bytes) = bytes :=
  MldsaGkr.Proof.Rom.bytes_pinDigest bytes

end MldsaGkr.Proof.Rom.Sets
