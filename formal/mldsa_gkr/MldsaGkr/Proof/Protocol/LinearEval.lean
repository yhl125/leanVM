import MldsaGkr.Proof.Protocol.LinearKernel
import MldsaGkr.Proof.Protocol.RowForms
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency TerminalDraw
open MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def publicCoord (p : Nat) : SparseRow E p →ₗ[E] E := LinearMap.proj none

def evalSide {p} (rhs : Bool) (x : Fin (roundCount p) → E) :
    SparseRow E p →ₗ[E] E := if rhs then publicCoord p else coefficient x

def localWeight (rhs : Bool) (y : List E) (i : Nat) := if rhs then 1 else kernelTap y i
def localBit (rhs : Bool) (z wd : List E) (a : Nat) :=
  if rhs then 0 else kernelTap wd (a/64) * kernelTap z (a%64)

theorem cell_none {p} (i : Fin (2^p)) (a : Nat) : cellRow (E := E) i a none = 0 := by
  unfold cellRow
  split <;> simp

theorem eval_cell {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 16) (rhs : Bool) (i : Fin (2^p)) (a : Nat) :
    evalSide rhs x (cellRow i a) = localWeight rhs y i * localBit rhs z wd a := by
  cases rhs
  · exact cell_kernel x z y wd split hz hy hw i a
  · simpa [evalSide,localWeight,localBit,publicCoord] using cell_none i a

theorem eval_constant {p} (x : Fin (roundCount p) → E) (rhs : Bool) (v : E) :
    evalSide rhs x (Pi.single none v) = if rhs then v else 0 := by
  cases rhs
  · exact constant_coefficient x v
  · simp [evalSide,publicCoord]

theorem eval_word {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 16) (rhs : Bool) (i : Fin (2^p)) (w : Nat) :
    evalSide rhs x (packedWordRow i w) = if rhs then 0 else wordKernel z * kernelTap y i * kernelTap wd w := by
  cases rhs
  · exact word_kernel x z y wd split hz hy hw i w
  · simp [evalSide,publicCoord,packedWordRow,cell_none]

theorem eval_position {p} (pos y : List E) (hp : pos.length = p) (hy : y.length = p) (rhs : Bool) :
    (∑ i : Fin (2^p), eqAt pos i * localWeight rhs y i) = if rhs then 1 else eqEval pos y := by
  cases rhs with
  | false =>
    have tap (i : Fin (2^p)) : localWeight false y i = eqAt y i := by simp [localWeight,kernelTap_eq,hy]
    simp only [tap,Bool.false_eq_true,ite_false]
    have eq := multiply_kernels pos y (hp.trans hy.symm)
    simpa only [hp,←Fin.sum_univ_eq_sum_range] using eq
  | true => simp only [localWeight,ite_true,mul_one]; simpa only [hp,←Fin.sum_univ_eq_sum_range] using sum_eqAt pos

/-- Location and position are sampled separately but occupy one LSB-first cube in the Keccak reduction. -/
theorem unfold_foldRows {d p} (hd : d ≤ locationDim) (tau pos : List E)
    (ht : tau.length = locationDim) (hp : pos.length = p)
    (rows : Fin (2^p) → Fin (2^d) → SparseRow E p) (M : SparseRow E p →ₗ[E] E) :
    M (foldRows hd (fun i => (tau++pos).getD i.val 0) rows) =
      ∑ i : Fin (2^p), ∑ j : Fin (2^d), eqAt pos i * eqAt (tau.take d) j * M (rows i j) := by
  let x := fun i : Fin (drawDim p) => (tau++pos).getD i.val 0
  let low := fun i : Fin d => x ((i.castLE hd).castAdd p)
  let high := fun i : Fin p => x (i.natAdd locationDim)
  have lo : List.ofFn low = tau.take d := by
    apply List.ext_getElem
    · simp [ht,hd]
    · intro i hi hj
      have fit : i < tau.length := by simp only [List.length_take] at hj; lia
      simp only [List.getElem_ofFn,low,x,Fin.val_castAdd,Fin.val_castLE,List.getElem_take,
        List.getD_eq_getElem?_getD,List.getElem?_append_left fit,List.getElem?_eq_getElem fit,Option.getD_some]
  have hi : List.ofFn high = pos := by
    apply List.ext_getElem
    · simp [hp]
    · intro i hi hj
      simp only [List.getElem_ofFn,high,x,Fin.val_natAdd,List.getD_eq_getElem?_getD,
        List.getElem?_append_right (show tau.length ≤ locationDim+i by lia),
        show locationDim+i-tau.length = i by lia,List.getElem?_eq_getElem hj,Option.getD_some]
  rw [foldRows,map_sum,←(Fin.appendEquiv d p).sum_comp,Fintype.sum_prod_type,sum_comm]
  conv_rhs =>
    rw [←(address p).sum_comp]
    enter [2,z]
    rw [←(address d).sum_comp]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  simp only [Fin.appendEquiv_apply,Fin.append_left,Fin.append_right,map_smul,smul_eq_mul]
  apply congrArg (· * M (rows (address p b) (address d a)))
  change weight (x ∘ coordinates hd) (Fin.append a b) = _
  have split : weight (x ∘ coordinates hd) (Fin.append a b) = weight low a * weight high b := by
    simp [weight,Fin.prod_univ_add,coordinates,low,high]
  rw [split,weight_eqAt,weight_eqAt,lo,hi,mul_comm]

end
end MldsaGkr.Proof.Protocol

