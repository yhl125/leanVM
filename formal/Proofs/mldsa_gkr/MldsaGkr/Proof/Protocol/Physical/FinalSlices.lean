import MldsaGkr.Proof.Protocol.Physical.Slices
import MldsaGkr.Proof.Protocol.Physical.OpeningJoin
import MldsaGkr.Proof.Protocol.FinalSlices

namespace MldsaGkr.Proof.Protocol.Physical
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open MldsaGkr.Verifier (slices)
open Verifier.Sets
open MldsaGkr.Reduction TerminalDraw Linear
open MldsaGkr.Reduction.LinearConsistency (lowPart highPart)
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset
noncomputable section

variable (p : Params) (hp : Wide p)

private theorem split_point {k n : Nat} (r : Fin (k+n) → E) :
    List.ofFn r = List.ofFn (lowPart r) ++ List.ofFn (highPart r) := List.ofFn_add

/-- The last linear consistency comparison uses exactly the stack slices consumed by Ring A. -/
theorem linear_final_slices (n : Subject (variant p hp)) (q : Candidate n.toHeaderShape.toShape)
    (Ω : Bits (roundCount n.depth) → E) (r : Fin (roundCount n.depth) → E) (c : E)
    (sent : Fin 64 → E) (wrong : c ≠ MvPolynomial.eval r (productPoly (selectedStack p hp n q) Ω))
    (pass : MvPolynomial.eval r (Sumcheck.interpolate id Ω) *
      dot (eqKernel ((List.ofFn r).take 6)) (List.ofFn sent) = c) :
    slices (n.depth+11) ((List.ofFn r).drop 6) q ≠ sent := by
  have split := split_point (k := 6) (n := wordDim n.depth) r
  have len := List.length_ofFn (f := lowPart (k := 6) r)
  have ht : (List.ofFn r).take 6 = List.ofFn (lowPart r) := by rw [split]; simpa only [len] using (List.take_left (l₁ := List.ofFn (lowPart r)) (l₂ := List.ofFn (highPart r)))
  have hd : (List.ofFn r).drop 6 = List.ofFn (highPart r) := by rw [split]; simpa only [len] using (List.drop_left (l₁ := List.ofFn (lowPart r)) (l₂ := List.ofFn (highPart r)))
  intro equal
  apply wrong
  rw [productPoly, map_mul]
  have he := stack_eval (selectedStack p hp n q) r
  rw [he, ←pass, ht, ←combineSlices_dot]
  have hs : sent = slice (selectedStack p hp n q) (highPart r) := by
    funext k
    rw [linear_slice, ←equal, hd]
  rw [hs]

/-- A false linear or Keccak input slice survives as an opening obligation, including on an empty candidate set. -/
theorem slice_routes {n : Subject (variant p hp)} {d : Verifier.Digest} {h : List Ev} {ra rb : List E}
    {sa sb : Fin 64 → E} (len : rb.length = laneHeight (variant p hp) n.depth+6) (hs : n.separated h)
    (pending : n.good d h ∨ ∀ q, n.winner h = some q →
      slices (n.depth+11) ra q ≠ sa ∨
      ¬slicesTrue (laneHeight (variant p hp) n.depth) (Keccak.Sets.qk n.toHeaderShape.toShape (selectedStack p hp n q)) rb (List.ofFn sb)) :
    n.separated h ∧ (n.good d h ∨ finalDoom p hp n h ra rb sa sb) := by
  refine ⟨hs,pending.imp_right ?_⟩
  intro reduced q selected ok
  exact (reduced q selected).elim (fun hw => hw ok.1)
    (fun hw => hw ((keccak_slices p hp n q rb len sb).mpr ok.2.1))

end
end MldsaGkr.Proof.Protocol.Physical
