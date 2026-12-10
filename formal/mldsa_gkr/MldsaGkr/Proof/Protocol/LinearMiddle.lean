import MldsaGkr.Proof.Protocol.LinearWords
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency TerminalDraw
open MldsaGkr.Bridge
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def middleRow (p : Nat) (pt : List E) (v : E) : SparseRow E p :=
  Pi.single none v + ∑ j ∈ range (2^pt.length),
    eqAt pt j • wordRow p (j%2^p) (j/2^p)

theorem middle_row_value (n : Verifier.Subject) (q : Keccak.Candidate n) (pt : List E) (v : E)
    (len : pt.length = Keccak.height n + 6) :
    rowValue (selectedStack n q) (middleRow n.depth pt v) = v + Keccak.middleValue n q pt := by
  rw [middleRow,map_add,map_sum,Keccak.middleValue_eq _ _ len]
  have con : rowValue (selectedStack n q) (Pi.single none v) = v := by simp [rowValue,lhs]
  rw [con,len]
  apply congrArg (v + ·)
  apply sum_congr rfl
  intro j _
  rw [map_smul,physical_word _ _ _ _ (Nat.mod_lt _ (by positivity))]
  change eqAt pt j * Keccak.embedLane (PhysicalKeccak.stack n (Keccak.stack n q)
    (j%2^n.depth + 2^n.depth*(j/2^n.depth))) = _
  rw [Nat.mod_add_div]
  rfl

theorem prefix_kernel (pt a : List E) (fit : pt.length ≤ a.length) :
    (∑ j ∈ range (2^pt.length), eqAt pt j * eqAt a j) =
      eqEval pt (a.take pt.length) * prodE ((a.drop pt.length).map (1+·)) := by
  let lo := a.take pt.length
  let hi := a.drop pt.length
  have len : lo.length = pt.length := by simp [lo,fit]
  have zero (u : List E) : eqAt u 0 = prodE (u.map (1+·)) := by
    rw [LeanVM.Protocol.EndToEnd.Front.prodE_eq_prod]
    induction u with
    | nil => simp
    | cons x xs ih => simp [eqAt_cons,ih]
  have val (j : Nat) (hj : j < 2^pt.length) : eqAt a j = eqAt lo j * eqAt hi 0 := by
    conv_lhs => rw [←List.take_append_drop pt.length a]
    rw [eqAt_append,show 2^(a.take pt.length).length = 2^pt.length from congrArg (2^·) len,
      Nat.div_eq_of_lt hj]
  rw [←zero,←multiply_kernels pt _ len.symm,sum_mul]
  exact sum_congr rfl fun j hj => by rw [val _ (mem_range.mp hj),mul_assoc]

theorem middle_side {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 16) (pt : List E) (v : E) (fit : pt.length ≤ p+16) (rhs : Bool) :
    evalSide rhs x (middleRow p pt v) = if rhs then v else
      wordKernel z * eqEval pt ((y++wd).take pt.length) * prodE (((y++wd).drop pt.length).map (1+·)) := by
  rw [middleRow,map_add,map_sum,eval_constant]
  simp only [map_smul,smul_eq_mul,side_word x z y wd split hz hy hw]
  cases rhs with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,ite_false,zero_add]
    have ew (j : Nat) (hj : j < 2^pt.length) :
        kernelTap y (j%2^p) * kernelTap wd (j/2^p) = eqAt (y++wd) j := by
      have il := Nat.mod_lt j (Nat.two_pow_pos p)
      have high : j/2^p < 2^16 := by
        apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
        rw [mul_comm,←pow_add]
        exact hj.trans_le (Nat.pow_le_pow_right (by decide) fit)
      rw [kernelTap_eq,kernelTap_eq,hy,hw,ite_eq_left il,ite_eq_left high]
      have e := eqAt_append_split y wd (l := j%2^p) (hy ▸ il) (j/2^p)
      simpa only [hy,Nat.mod_add_div] using e.symm
    rw [mul_assoc,←prefix_kernel pt _ (by simpa [hy,hw] using fit),mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [←ew j (mem_range.mp hj)]
    ring

end
end MldsaGkr.Proof.Protocol

