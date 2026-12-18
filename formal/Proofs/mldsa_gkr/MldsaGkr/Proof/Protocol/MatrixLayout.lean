import MldsaGkr.Proof.Protocol.MatrixTerms
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem theta_size (t : E) : (thetaArray t).size = 685 := by
  have len (a : E) : ∀ k, (powersFrom a t k).length=k := by
    intro k; induction k generalizing a with
    | zero => rfl
    | succ k ih => simp [powersFrom,ih]
  simp only [thetaArray,List.size_toArray,powers,len]
  rfl

theorem matrix_layout {p} (n : Nat) (d : Verifier.Digest) (os : List RowOpening)
    (k : KeccakResult) (vs : List InputsMsg) (x : Fin (drawDim p) → E) (M : SparseRow E p →ₗ[E] E) (t : E) :
    let rows := publicRows n p d os k vs
    let th := thetaArray t
    M (combined rows x t) =
      (flatSchedules.map fun (f,id,_) => th.getD id 0 * M (foldRows (local_le f) x (familyRow f))).sum +
      th.getD 17 0 * M (termRow rows x (.wiring 17)) + th.getD 18 0 * M (termRow rows x (.wiring 18)) +
      (∑ l : Fin 25, th.getD (19+l.val) 0 * M (laneRow n p k l)) +
      (∑ j : Fin 615, th.getD (45+j.val) 0 * M (openingRow (os.getD j noOpening))) +
      (∑ f : Fin 3, ∑ s : Fin 8, th.getD (660+8*f.val+s.val) 0 * M (inputRowAt p (bfFamily f) (vs.getD f noInput) s.val)) +
      th.getD 684 0 * M (inputRowAt p .pw (vs.getD 3 noInput) 0) := by
  intro rows th
  rw [matrix_terms,sum_blocks]
  have wire := wire_blocks M rows x (fun i => th.getD i 0)
  change (∑ s : Fin 19, th.getD s.val 0 * M (termRow rows x (.wiring s))) + _ + _ + _ + _ + _ = _
  have zero : termRow rows x .middle = 0 := rfl
  have unused : rawSum rows x M (thetaArray t) .middle = 0 := by rw [rawSum,zero,map_zero,mul_zero]
  rw [wire,unused,add_zero]
  rfl

end
end MldsaGkr.Proof.Protocol

