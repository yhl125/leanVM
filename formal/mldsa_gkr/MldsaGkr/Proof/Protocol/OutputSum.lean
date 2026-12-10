import MldsaGkr.Proof.Protocol.WiringSum
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency KeccakGkr
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxHeartbeats 1000000

private theorem lane_dot (th : Array E) (out : List E) (ht : 44≤th.size) (ho : out.length=25) :
    dot ((th.toList.drop 19).take 25) out = ∑ l : Fin 25, th.getD (19+l.val) 0*out.getD l.val 0 := by
  have len : ((th.toList.drop 19).take 25).length=25 := by simp; lia
  rw [dot_eq _ _ (len.trans ho.symm),len,Fin.sum_univ_eq_sum_range (fun j => th.getD (19+j) 0*out.getD j 0) 25]
  apply sum_congr rfl
  intro l hl
  have lt := mem_range.mp hl
  have left : l<((th.toList.drop 19).take 25).length := by rw [len]; exact lt
  have right : 19+l<th.size := by lia
  rw [List.getD_eq_getElem _ _ left,Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem right]
  simp only [Option.getD_some,List.getElem_take,List.getElem_drop,Array.getElem_toList]

theorem lanes_matrix {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) (n : Nat) (k : KeccakResult) (hk : k.out.length=25) (th : Array E) (ht : 44≤th.size) :
    (∑ l : Fin 25, th.getD (19+l.val) 0 * evalSide rhs x (laneRow n p k l)) =
      (∑ i ∈ range (2^p), ∑ t ∈ range 128, ∑ l ∈ range 25,
        outElem n p th k.inst (nativeWord rhs z y wd) (nativeLit rhs) i t l) +
      (if rhs then dot ((th.toList.drop 19).take 25) k.out else 0) := by
  let val := outElem n p th k.inst (nativeWord rhs z y wd) (nativeLit rhs)
  have word := word_side x z y wd split hz hy hw rhs
  have lit := lit_side x rhs
  have row (l : Fin 25) : th.getD (19+l.val) 0 * evalSide rhs x (laneRow n p k l) =
      (∑ i ∈ range (2^p), ∑ t ∈ range 128, val i t l) +
        th.getD (19+l.val) 0 * (if rhs then k.out.getD l.val 0 else 0) := by
    rw [laneRow,map_add,eval_constant,mul_add,add_comm,map_sum,mul_sum]
    apply congrArg (· + _)
    apply sum_congr rfl
    intro i _
    rw [map_sum,mul_sum]
    apply sum_congr rfl
    intro t _
    rw [map_smul,smul_eq_mul,map_output,word,lit]
    unfold val outElem
    ring
  simp_rw [row]
  rw [sum_add_distrib]
  apply congrArg₂ (·+·)
  · rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    exact Fin.sum_univ_eq_sum_range (val i t) 25
  · cases rhs <;> simp only [Bool.false_eq_true,ite_false,mul_zero,sum_const_zero,ite_true,lane_dot _ _ ht hk]

theorem mid_matrix {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) (k : KeccakResult) (hk : keccakShape p k) :
    evalSide rhs x (middleRow p k.mid.point k.mid.value) = midElem rhs z (y++wd) k := by
  obtain ⟨⟨li,_,_,slot,ls,pt⟩,_⟩ := hk
  have fit : k.mid.point.length≤p+16 := by simp [pt,li,ls]
  rw [middle_side x z y wd split hz hy hw _ _ fit rhs,midElem,bitWeight_eq]

end
end MldsaGkr.Proof.Protocol

