import MldsaGkr.Proof.Verify
import LeanVM.Protocol.EndToEnd.Sound.Statements

import Common.Lanes

namespace MldsaGkr.Proof.Rom
open MldsaGkr.Verifier
open LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash

def innerSeed (d : Verifier.Digest) : Seed := ⟨[], fun _ => seedInput Verify.iv d⟩

theorem inner_seed_injective (d d' : Verifier.Digest) (ds ds' : List Verifier.Digest)
    (h : (innerSeed d).fin ds = (innerSeed d').fin ds') : d = d' := by
  simpa only [innerSeed, pdOf_seedInput] using congrArg pdOf h

def innerSeeds (_n _p : Nat) : Seeds Verifier.Digest where
  seed := innerSeed
  root := innerRoot
  offs := []
  refs _ _ hl _ hi := by change _ = 0 at hl; lia
  cap0 _ _ := capOf_seedInput _ _
  inj _ _ _ _ _ _ _ _ h := inner_seed_injective _ _ _ _ h

theorem verifierFam_inner (n p : Nat) (z : Verifier.Digest × Proof) :
    verifierFam (innerSeeds n p) (innerAnyProgram n p) z =
      verifierComp (innerSeed z.1) (innerProgram n p z.1) z.2 := by
  simp only [verifierFam, innerSeeds, nodeAt_innerRoot]

open LeanVM.RpmVcv in
theorem bytes_pinDigest (bytes : MldsaGkr.Bridge.StatementTree.Digest) : innerBytes (pinDigest bytes) = bytes := by
  apply Vector.ext
  intro i hi
  have h4 : i/8 < 4 := by lia
  have h8 : i%8 < 8 := by lia
  simp only [innerBytes, Vector.getElem_ofFn]
  rw [getElem!_pos (pinDigest bytes) (i/8) h4]
  simp only [pinDigest, Vector.getElem_ofFn]
  rw [← wordBytes_getD _ _ h8, wordBytes_leLane_getD _ _ _ h8]
  rw [Nat.div_add_mod, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

end MldsaGkr.Proof.Rom
