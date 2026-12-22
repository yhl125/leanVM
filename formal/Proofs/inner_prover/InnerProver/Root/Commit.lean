import InnerProver.Root.Views
import MldsaGkr.Size
import MldsaGkr.Proof.Keccak.Spec
import LeanVM.Prover.Ntt
import LeanVM.Protocol.Whir.Complete.Opening

namespace MldsaGkr.Prover
open Root
open Bridge.Records (Stack)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Complete LeanVM.Prover

private theorem stack_size (p : Nat) : 2^(16+p) = 2^p * 65536 := by
  rw [pow_add, Nat.mul_comm]
  rfl

/-- Preserve the physical index and the little-endian bits of every word. -/
def stackColumn (p : Nat) (g : Stack (2^p)) : Column (16+p) :=
  ⟨Vector.ofFn fun i => K.ofLane ⟨g (i.cast (stack_size p))⟩⟩

theorem stackColumn_read (p : Nat) (g : Stack (2^p)) (x : Nat) :
    (stackColumn p g).values.getD x 0 = K.ofLane (Bridge.MatrixBinding.wordView g x) := by
  simp only [stackColumn, Vector.getD, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?,
    Array.getElem?_ofFn, Bridge.MatrixBinding.wordView]
  by_cases hx : x < 2^(16+p)
  · rw [dite_eq_left hx, dite_eq_left (hx.trans_eq (stack_size p))]
    rfl
  · rw [dite_eq_right hx, dite_eq_right (show ¬x < 2^p * 65536 by rwa [← stack_size])]
    rfl

theorem stackColumn_stack (n : Nat) (g : WordStack n) :
    Proof.Keccak.stack (shape n) (stackColumn (depth n) g) = sized n g := by
  funext i
  simp only [Proof.Keccak.stack, stackColumn, Vector.get, Vector.toArray_ofFn, Array.getElem_ofFn]
  rfl

theorem stackColumn_qk (n : Nat) (g : WordStack n) (x : Nat) :
    (stackColumn (depth n) g).values.getD x 0 = Proof.Keccak.qk (shape n) (sized n g) x := by
  rw [stackColumn_read]
  exact congrArg (fun w => K.ofLane (w x))
    (Bridge.BatchConclusion.wordView_reindex (shape n).pow_depth.symm g).symm

theorem stackColumn_zero (n : Nat) (g : WordStack n) (x : Nat)
    (hx : packedWords * 2 ^ depth n ≤ x) :
    (stackColumn (depth n) (canonical n g)).values.getD x 0 = 0 := by
  rw [stackColumn_read, Bridge.MatrixBinding.wordView]
  split
  · simp only [canonical, Nat.not_lt.mpr hx, ite_false]
    rfl
  · rfl

/-- Each lane contains 1024 words per padded position. Lane 43 starts at 44032 P. -/
theorem root_lanes (n : Nat) (g : WordStack n) (x : Nat)
    (hx : 43 * 2 ^ (16 + depth n - 6) ≤ x) :
    (stackColumn (depth n) (canonical n g)).values.getD x 0 = 0 := by
  apply stackColumn_zero
  rw [show 16 + depth n - 6 = 10 + depth n by omega, pow_add] at hx
  change 43026 * 2 ^ depth n ≤ x
  omega

theorem root_shaped (n : Nat) (g : WordStack n) :
    RowShaped 64 43 (stackWord (16 + depth n) 1 (stackColumn (depth n) (canonical n g))) :=
  ⟨by decide, wellShaped_stackWord _ _ _, take_stackWord (lanes := 43) _ (root_lanes n g)⟩

theorem root_leading_zeros (n : Nat) (g : WordStack n) (j : Nat) :
    (stackWord (16 + depth n) 1 (stackColumn (depth n) (canonical n g)) j).take 21 =
      List.replicate 21 0 :=
  (root_shaped n g).zeros j

theorem root_geometry_eq (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) :
    root (generated (depth n)) = VerifierProgram.readCommitment (depth n + 11) 64 43 := by
  have checked : Checked (depth n) (generated (depth n)) := (profile n lo ((tag_iff_count n).mpr hi)).2
  obtain ⟨lv, rest, cfg, fold, rate⟩ := root_geometry checked
  simp only [root, cfg, LeanVM.Protocol.Verifier.levelHeight, fold, rate]
  rw [show 16 + depth n - 6 + 1 = depth n + 11 by omega]
  rfl

theorem commit_complete (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24) (g : WordStack n) (cs : Commits) :
    let μ := 16 + depth n
    let q := stackColumn (depth n) (canonical n g)
    Follows (fun cs' _ _ => cs' = cs ++ [stackCommit μ 1 q])
      (Script.commitS (stackWordFast μ 1 q.values.toArray)) (root (generated (depth n))) cs := by
  have hp := (depth_le_iff n 24).mpr ⟨by decide, hi⟩
  dsimp only
  rw [Enc.stackWordFast_eq (by omega), root_geometry_eq n lo hi]
  rw [show depth n + 11 = 16 + depth n - 6 + 1 by omega]
  exact Follows.commitS_commitP (root_shaped n g) cs

end MldsaGkr.Prover
