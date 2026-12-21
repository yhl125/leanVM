import MldsaGkr.Proof.Protocol.MatrixLayout
import MldsaGkr.Proof.Protocol.Physical.MatrixTerms

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Verifier.Sets (boundaryStart flatIds)
open Profiles (Variant layout)
open Reduction.LinearConsistency (drawDim)
variable (V : Variant)

theorem theta_size (t : E) : (thetaArray V t).size = (layout V).linearItems := by
  have len (a : E) : ∀ k, (powersFrom a t k).length=k := by
    intro k; induction k generalizing a with
    | zero => rfl
    | succ k ih => simp [powersFrom,ih]
  simp only [thetaArray,List.size_toArray,powers,len,Verifier.Sets.Data.thetaExponents,List.length_range]

theorem matrix_layout {p} (n : Nat) (d : Verifier.Digest) (os : List RowOpening)
    (k : KeccakResult) (vs : List InputsMsg) (x : Fin (drawDim p) → E) (M : SparseRow E p →ₗ[E] E) (t : E) :
    let rows := publicRows V n p d os k vs
    let th := thetaArray V t
    M (combined rows x t) =
      (flatIds.map fun id => th.getD id 0 * M (pinFold V x id)).sum +
      th.getD 17 0 * M (termRow rows x (.wiring 17)) + th.getD 18 0 * M (termRow rows x (.wiring 18)) +
      (∑ l : Fin 25, th.getD (19+l.val) 0 * M (laneRow V n p k l)) +
      (∑ j : Fin (layout V).openings, th.getD (45+j.val) 0 * M (openingRow (os.getD j noOpening))) +
      (∑ f : Fin 3, ∑ s : Fin 8, th.getD (boundaryStart V f.val+s.val) 0 * M (inputRowAt V p (bfFamily f) (vs.getD f noInput) s.val)) +
      th.getD (boundaryStart V 3) 0 * M (inputRowAt V p .pointwise (vs.getD 3 noInput) 0) := by
  intro rows th
  rw [matrix_terms,sum_blocks]
  have wire := wire_blocks V M rows x (fun i => th.getD i 0)
  change (∑ s : Fin 19, th.getD s.val 0 * M (termRow rows x (.wiring s))) + _ + _ + _ + _ + _ = _
  have zero : termRow rows x .middle = 0 := rfl
  have unused : rawSum V rows x M (thetaArray V t) .middle = 0 := by rw [rawSum,zero,map_zero,mul_zero]
  rw [wire,unused,add_zero]
  rfl

end
end MldsaGkr.Proof.Protocol.Physical
