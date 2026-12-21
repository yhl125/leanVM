import MldsaGkr.WhirExt.Opening
import MldsaGkr.Soundness.SetsRom.Opening

namespace MldsaGkr.WhirExt.Sets
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant depth_le)
open Verifier.Sets (DepthOK)
open Profiles (layout schedule suffixSchedule)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.KeccakHash

variable (p : Params) (hp : Wide p) {d : Nat}

theorem xcut_verifyStackedOpeningG {H : Bytes → Option Digest256} {F : KeccakState → Option KeccakState}
    (d : Nat) (cs : List StackClaim) :
    XCut H F (Soundness.SetsRom.openingG p hp d cs)
      (verifyStackedOpeningCutS (suffixSchedule (variant p hp) d) cs) := by
  rw [Soundness.SetsRom.opening_eq]
  exact WhirExt.xcut_verifyStackedOpeningG _ _

theorem skFront_root (ok : DepthOK (variant p hp) d) :
    skCommitStackS (suffixSchedule (variant p hp) d) (layout (variant p hp)).live =
      [.commit (d+12) 64 (layout (variant p hp)).live] := by
  obtain ⟨l,rest,hc,hf,_,ht⟩ := Profiles.root_geometry (variant p hp) ok.1 (depth_le ok)
  change config (suffixSchedule (variant p hp) d) = l :: rest at hc
  delta skCommitStackS
  rw [hc, show 16+(d+1) = 17+d by omega]
  dsimp only
  rw [ht,hf]
  rfl

theorem skel_root (ok : DepthOK (variant p hp) d) :
    SkelP (Profiles.rootFor 17 (layout (variant p hp)).words (schedule (variant p hp) d))
      (skCommitStackS (suffixSchedule (variant p hp) d) (layout (variant p hp)).live) fun _ => True := by
  rw [skFront_root p hp ok, Profiles.root_shape _ ok.1 (depth_le ok)]
  exact skel_readCommitment _ _ _

end MldsaGkr.WhirExt.Sets
