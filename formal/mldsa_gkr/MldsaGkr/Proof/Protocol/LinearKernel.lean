import MldsaGkr.Proof.Protocol.LinearCells
import LeanVM.Guest.B1.KeccakGkr.ShiftMath
import LeanVM.Protocol.Whir.Complete.Tables

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency TerminalDraw
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section

def kernelTap (xs : List E) (j : Nat) := (eqKernel xs).toArray.getD j 0

theorem kernelTap_eq (xs : List E) (j : Nat) :
    kernelTap xs j = if j < 2^xs.length then eqAt xs j else 0 := by
  simp only [kernelTap,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
    ←List.getD_eq_getElem?_getD,eqKernel_getD]

theorem multiply_kernels (a b : List E) (len : a.length = b.length) :
    (∑ j ∈ range (2^a.length), eqAt a j * eqAt b j) = eqEval a b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [eqEval]
  | cons x a ih =>
    cases b with
    | nil => simp at len
    | cons y b =>
      simp only [List.length_cons,Nat.add_left_inj] at len
      rw [List.length_cons,sum_cube_succ,LeanVM.Protocol.Whir.Complete.eqEval_cons,←ih b len,mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [eqAt_cons,show 2*j%2 = 0 by lia,show (2*j+1)%2 = 1 by lia,
        show 2*j/2=j by lia,show (2*j+1)/2=j by lia,zero_ne_one,ite_false,ite_true]
      ring_nf
      simp [show (2:E) = 0 by exact CharP.cast_eq_zero E 2]

theorem cell_kernel {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 16) (i : Fin (2^p)) (a : Nat) :
    coefficient x (cellRow i a) =
      kernelTap y i * (kernelTap wd (a/64) * kernelTap z (a%64)) := by
  rw [cell_coefficient,split]
  simp only [kernelTap_eq,hz,hy,hw,i.isLt,ite_true,Nat.reducePow,Nat.mod_lt _ (by decide : 0<64)]
  split_ifs with bound
  · have lo : a%64 < 2^z.length := by rw [hz]; exact Nat.mod_lt _ (by decide)
    have mid : i.val < 2^y.length := hy ▸ i.isLt
    have e := eqAt_append_split z (y++wd) lo (i.val+2^p*(a/64))
    have m := eqAt_append_split y wd mid (a/64)
    simp only [hz,Nat.reducePow] at e
    rw [hy] at m
    rw [e,m]
    ring
  · ring

def wordKernel (z : List E) := ∑ j : Fin 64, kernelTap z j * eOfNat (2^j.val)

theorem word_kernel {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 16) (i : Fin (2^p)) (w : Nat) :
    coefficient x (packedWordRow i w) = wordKernel z * kernelTap y i * kernelTap wd w := by
  rw [packedWordRow,map_sum,wordKernel,sum_mul,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [map_smul,cell_kernel x z y wd split hz hy hw]
  simp only [smul_eq_mul,Nat.mul_add_div (by decide : 0<64),Nat.div_eq_of_lt j.isLt,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  ring

theorem constant_coefficient {p} (x : Fin (roundCount p) → E) (v : E) :
    coefficient x (Pi.single none v) = 0 := by
  simp [coefficient]

theorem opening_kernel {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length = 6) (hy : y.length = p)
    (hw : wd.length = 16) (o : RowOpening) (hp : o.position.length = p) :
    coefficient x (openingRow o) = eqEval o.position y *
      ∑ j ∈ range (2^o.point.length), eqAt o.point j * (kernelTap wd ((o.base+j)/64) * kernelTap z ((o.base+j)%64)) := by
  rw [openingRow,map_add,constant_coefficient,zero_add,map_sum]
  simp only [map_smul,map_sum,smul_eq_mul,cell_kernel x z y wd split hz hy hw]
  rw [←multiply_kernels _ _ (hp.trans hy.symm),hp,←Fin.sum_univ_eq_sum_range,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [kernelTap_eq,hy,ite_eq_left i.isLt,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

end
end MldsaGkr.Proof.Protocol

