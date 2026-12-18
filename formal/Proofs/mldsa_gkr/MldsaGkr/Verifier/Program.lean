import MldsaGkr.Verifier.MoveRules
import MldsaGkr.Size

namespace MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile VerifierProgram
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

def reducedClaims (n p : Nat) (d : LeanVM.Protocol.Digest256) : VerifierProgram (List StackClaim) := do
  let outOfDomain ← oodFrag p
  let (β, leaves) ← productFrag p
  let opens ← rowcheckFrag p β leaves
  let k ← keccakFrag p
  let b8 ← gadgetFrag p .eightButterflies
  let b4 ← gadgetFrag p .fourButterflies
  let b1 ← gadgetFrag p .oneButterfly
  let pw ← gadgetFrag p .pw
  let (r,s) ← lincheckFrag n p d opens k [b8,b4,b1,pw]
  let a ← ringAFrag r s
  let b ← ringBFrag k.point k.slices
  return stackClaims p a b outOfDomain

attribute [local irreducible] Moves ringSwitch readOod gadgetFrag keccakFrag lincheckFrag productFrag rowcheckFrag
set_option maxHeartbeats 500000 in
theorem reducedMoves (n p : Nat) (hp : p ≤ 24) (d : LeanVM.Protocol.Digest256) :
    NoCommit (grindCap n p) (reducedClaims n p d) := by
  have hb : LeanVM.Protocol.EndToEnd.Sound.grindCap ≤ grindCap n p := Nat.le_max_left _ _
  unfold reducedClaims
  exact Moves.seq' (moves_readOod (g := (· ≤ grindCap n p)) (16+p)) fun _ _ =>
    Moves.seq' (productMoves n p) fun (β,leaves) _ =>
    Moves.seq' (rowMoves hb p hp β leaves) fun _ _ =>
    Moves.seq' (keccakMoves hb p hp) fun _ _ =>
    Moves.seq' (gadgetMoves hb p hp .eightButterflies) fun _ _ =>
    Moves.seq' (gadgetMoves hb p hp .fourButterflies) fun _ _ =>
    Moves.seq' (gadgetMoves hb p hp .oneButterfly) fun _ _ =>
    Moves.seq' (gadgetMoves hb p hp .pw) fun _ _ =>
    Moves.seq' (linearMoves hb n p hp _ _ _ _) fun (r,s) _ =>
    Moves.seq' (moves_ringSwitch (g := (· ≤ grindCap n p)) r s) fun _ _ =>
    Moves.seq' (moves_ringSwitch (g := (· ≤ grindCap n p)) _ _) fun _ _ => Moves.pure trivial


def program (n : Nat) (s : Schedule (depth n)) (d : Digest256) : VerifierProgram Bool := do
  require (validCount n)
  shapeFrag n (depth n)
  root s
  let cs ← reducedClaims n (depth n) d
  plainOpening s cs
  return true

theorem program_off_tag {n : Nat} (outside : n = 0 ∨ 2^24 < n)
    (s : Schedule (depth n)) (d : Digest256) : program n s d = .fail :=
  reject_size outside _

theorem reduced_rows (n p : Nat) (hp : p ≤ 24) (d : Digest256) :
    Rows (fun _ => True) (reducedClaims n p d) := by
  have cap : grindCap n p ≤ 64 := Nat.max_le.mpr ⟨by decide, by lia⟩
  exact ((reducedMoves n p hp d).mono (fun _ h => h.trans cap) id (fun _ => id) (fun _ => id)).rows

theorem program_rows (n : Nat) (s : Schedule (depth n)) (d : Digest256) :
    Rows (fun _ => True) (program n s d) := by
  by_cases h : validCount n
  · have hp : depth n ≤ 24 := by have := h.2; lia
    exact Rows.bind (Moves.require _).rows fun _ _ =>
      Rows.bind (shapeMoves 64 n _).rows fun _ _ =>
        Rows.bind (root_rows s) fun _ _ => Rows.bind (reduced_rows n _ hp d) fun cs _ =>
          Rows.bind (opening_rows s cs) fun _ _ => Rows.ret trivial
  · simp only [program, require, h, ite_false, VerifierProgram.bind_eq, VerifierProgram.bind]
    trivial

end MldsaGkr.Verifier
