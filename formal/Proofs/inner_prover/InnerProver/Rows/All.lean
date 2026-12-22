import InnerProver.Rows.Rounds
import InnerProver.Rows.Messages
import InnerProver.Root.All

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (powers)
open LeanVM.Protocol.Whir.Complete LeanVM.Prover
open MldsaGkr.Verifier (PointClaim RowOpening)
open Bridge.Records (Stack)
open Bridge.ConstraintWiring (CubeRows)
open Proof.Protocol
open Root
set_option maxRecDepth 10000

namespace Rows

private def sendBlocks : List (List E) → Script Unit
  | [] => .ret ()
  | v::vs => do
    Script.sendList v
    sendBlocks vs

private theorem send_follow (com : Commits) (ts : List Verifier.Data.RowTemplate)
    (xs : List (List E)) (hs : xs.map List.length = ts.map (fun t => t.columns-t.views)) :
    Follows (fun com' _ b => com' = com ∧ b = xs)
      (sendBlocks xs) (ts.mapM fun t => VerifierProgram.readScalars (t.columns-t.views)) com := by
  induction ts generalizing xs with
  | nil =>
    cases xs with
    | nil => exact Follows.ret_ret ⟨rfl, rfl⟩
    | cons => contradiction
  | cons t ts ih =>
    cases xs with
    | nil => contradiction
    | cons v vs =>
      obtain ⟨len, shape⟩ := List.cons.inj hs
      dsimp only at len
      rw [sendBlocks, List.mapM_cons, ← len]
      refine Follows.bind_of (Follows.sendList_readN com v) ?_
      rintro _ _ _ ⟨rfl, rfl⟩
      rw [← Script.bind_ret (sendBlocks vs)]
      refine Follows.bind_of (ih vs shape) ?_
      rintro _ _ _ ⟨rfl, rfl⟩
      exact Follows.ret_ret ⟨rfl, rfl⟩

end Rows

open MldsaGkr.Prover.Rows

/-- Use only the stack, the PRODUCT result and the fresh draws. -/
def rowcheckScript (p : Nat) (g : Stack (2^p)) (β : E) (leaves : List PointClaim) :
    Script (List RowOpening) := do
  let τ ← Script.sampleN (14+p)
  let α ← Script.sampleE
  let (r,s) ← rounds τ (powers α 457) β leaves (14+p) [] (start g)
  let xs := retained s
  let sb := extra s
  Rows.sendBlocks xs
  Script.sendList sb
  return reportedOpen r xs sb

local macro "rowTerminal" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.terminal))

/-- The reader restores .sb from the extra views and .hd from the first 32 .he
entries before checking the same terminal evaluation as the last round. -/
theorem rowcheck_complete (p : Nat) (lo : 4 ≤ p) (hi : p ≤ 24) (g : Stack (2^p))
    (rows : ∀ i t, CubeRows g i t) (β : E) (leaves : List PointClaim)
    (hc : Leaves g β leaves) (com : Commits) :
    Follows (fun com' a b => com' = com ∧ a = b ∧ Openings g b)
      (rowcheckScript p g β leaves) (Verifier.rowcheckFrag p β leaves) com := by
  have _profile : 4 ≤ p ∧ p ≤ 24 := ⟨lo, hi⟩
  open VerifierProgram in
    unfold rowcheckScript Verifier.rowcheckFrag
    simp only [grindingBits, grindProofOfWork, ite_true, VerifierProgram.bind_eq, VerifierProgram.ret_bind]
    refine Follows.bind_of (Follows.sampleN_sampleN com (14+p)) ?_
    rintro com₁ τ _ ⟨rfl, rfl, hτ⟩
    refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
    rintro com₂ α _ ⟨rfl, rfl⟩
    have roundsOk := rounds_follow hc hτ α com₂ (14+p) [] (start g) (start_valid g)
      (by simp [Reduction.RowConstraints.dim])
    rw [initial_sum g β leaves rows hc τ α] at roundsOk
    refine Follows.bind_of roundsOk ?_
    rintro com₃ ⟨r,s⟩ ⟨pt,y⟩ ⟨rfl,eq,hr,valid,hv⟩
    dsimp only [List.nil_append] at eq hr valid hv
    subst pt
    obtain ⟨hs,hb⟩ := message_shape valid hr
    refine Follows.bind_of (Rows.send_follow com₃ _ _ hs) ?_
    rintro com₄ _ _ ⟨rfl, rfl⟩
    have extraOk := Follows.sendList_readN com₄ (extra s)
    rw [hb] at extraOk
    refine Follows.bind_of extraOk ?_
    rintro _ _ _ ⟨rfl, rfl⟩
    have cols := reported_columns g (rowPrior β leaves) r hr _ _ hs hb (message_truth valid hr)
    have pass := (congrArg (rowTerminal r τ (powers α 457) β leaves)
      (read_columns_list _ _ hs)).trans
      ((terminal_value β α leaves (leaf_shape hc) g τ r hτ hr _ cols).trans hv.symm)
    rw [require, ite_eq_left (by exact pass), VerifierProgram.ret_bind]
    exact Follows.ret_ret ⟨rfl, rfl, openings_true valid hr⟩

/-- Compose directly at the split in program_split, preserving the out-of-domain claim
and the original commitment for the later opening. -/
theorem root_rows_complete (n : Nat) (lo : 1 ≤ n) (hi : n ≤ 2^24)
    (D : D32) (g : WordStack n) (hg : Good n D g) :
    let p := depth n
    let a := canonical n g
    let q := stackColumn p a
    Follows (fun com u v => com = [stackCommit (16+p) 1 q] ∧
      OodTrue q u.1 v.1 ∧ u.2 = v.2 ∧ Openings a v.2)
      (do let (z,β,leaves) ← rootScript n a
          let os ← rowcheckScript p a β leaves
          return (z,os))
      (do let (c,β,leaves) ← rootProgram n
          let os ← Verifier.rowcheckFrag p β leaves
          return (c,os)) [] := by
  obtain ⟨_,_,rows,_⟩ := good_views n D _ (canonical_good n D g hg)
  have upper : depth n ≤ 24 := by
    have := ((sizeGuard_iff n).mpr ⟨lo, hi⟩).2
    omega
  refine Follows.bind_of (root_complete n lo hi D g hg) ?_
  rintro com ⟨z,u⟩ ⟨c,v⟩ ⟨e,hz,eq,hc⟩
  dsimp only at eq hc
  subst u
  refine Follows.bind_of (rowcheck_complete _ (depth_ge n) upper _ rows v.1 v.2 hc com) ?_
  rintro _ _ _ ⟨rfl, rfl, openings⟩
  exact Follows.ret_ret ⟨e,hz,rfl,openings⟩

end MldsaGkr.Prover
