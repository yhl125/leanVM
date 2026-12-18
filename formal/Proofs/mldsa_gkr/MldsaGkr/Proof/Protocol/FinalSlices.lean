import MldsaGkr.Proof.Protocol.Slices
import MldsaGkr.Proof.Protocol.OpeningJoin

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction TerminalDraw LinearConsistency
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr
open LeanVM.Protocol.EndToEnd.Front Finset
noncomputable section

theorem combineSlices_dot (z : Fin 6 → E) (s : Fin 64 → E) :
    combineSlices z s = dot (eqKernel (List.ofFn z)) (List.ofFn s) := by
  have length : (eqKernel (List.ofFn z)).length = 64 := by simp [eqKernel_length]
  have eq := dot_eqKernel (List.ofFn z) (List.ofFn s) (by simp)
  have full : (eqKernel (List.ofFn z)).take 64 = eqKernel (List.ofFn z) := List.take_of_length_le length.le
  simp only [List.length_ofFn, full] at eq
  rw [eq, ← Fin.sum_univ_eq_sum_range, combineSlices, ← (address 6).symm.sum_comp]
  simp only [weight_eqAt, Equiv.apply_symm_apply]
  apply sum_congr rfl
  intro i _
  apply congrArg (eqAt (List.ofFn z) i * ·)
  symm
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn, Nat.reducePow] using i.isLt)]
  exact List.getElem_ofFn ..

private theorem split_point {k n : Nat} (r : Fin (k+n) → E) :
    List.ofFn r = List.ofFn (lowPart r) ++ List.ofFn (highPart r) := List.ofFn_add

local macro "stackEval" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Reduction.LinearConsistency.Rounds `MldsaGkr.Reduction.LinearConsistency.stack_eval))

/-- The last linear consistency comparison uses exactly the stack slices consumed by Ring A. -/
theorem linear_final_slices (n : Verifier.Subject) (q : Keccak.Candidate n)
    (Ω : Bits (roundCount n.depth) → E) (r : Fin (roundCount n.depth) → E) (c : E)
    (sent : Fin 64 → E) (wrong : c ≠ MvPolynomial.eval r (productPoly (selectedStack n q) Ω))
    (pass : MvPolynomial.eval r (Sumcheck.interpolate id Ω) *
      dot (eqKernel ((List.ofFn r).take 6)) (List.ofFn sent) = c) :
    slices (n.depth+10) ((List.ofFn r).drop 6) q ≠ sent := by
  have split := split_point (k := 6) (n := wordDim n.depth) r
  have len := List.length_ofFn (f := lowPart (k := 6) r)
  have ht : (List.ofFn r).take 6 = List.ofFn (lowPart r) := by rw [split]; simpa only [len] using (List.take_left (l₁ := List.ofFn (lowPart r)) (l₂ := List.ofFn (highPart r)))
  have hd : (List.ofFn r).drop 6 = List.ofFn (highPart r) := by rw [split]; simpa only [len] using (List.drop_left (l₁ := List.ofFn (lowPart r)) (l₂ := List.ofFn (highPart r)))
  intro equal
  apply wrong
  rw [productPoly, map_mul]
  have he := stackEval (selectedStack n q) r
  rw [he, ←pass, ht, ←combineSlices_dot]
  have hs : sent = slice (selectedStack n q) (highPart r) := by
    funext k
    rw [linear_slice, ←equal, hd]
  rw [hs]

/-- A false linear or Keccak input slice survives as an opening obligation, including on an empty candidate set. -/
theorem slice_routes {n : Verifier.Subject} {d : Verifier.Digest} {h : List Ev} {ra rb : List E}
    {sa sb : Fin 64 → E} (len : rb.length = n.depth+13) (hs : n.separated h)
    (pending : n.good d h ∨ ∀ q, n.winner h = some q →
      slices (n.depth+10) ra q ≠ sa ∨
      ¬slicesTrue (Keccak.height n) (Keccak.qk n (Keccak.stack n q)) rb (List.ofFn sb)) :
    n.separated h ∧ (n.good d h ∨ finalDoom n h ra rb sa sb) := by
  refine ⟨hs,pending.imp_right ?_⟩
  intro reduced q selected ok
  exact (reduced q selected).elim (fun hw => hw ok.1)
    (fun hw => hw ((keccak_slices n q rb len sb).mpr ok.2.1))

end
end MldsaGkr.Proof.Protocol

