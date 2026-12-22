import InnerProver.Linear.Coordinates
import InnerProver.Linear.Rounds

namespace MldsaGkr.Prover.Linear
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Prover (mleA mleA_eq eqTable sumRange_eq getD_toList toList_eqTable)
open Bridge.Records Reduction.LinearConsistency Proof.Protocol

variable {p : Nat} {g : Stack (2^p)} {q : SparseRow E p} {a : Vector E (64*64)}
variable {w : Vector E (2^wordDim p)} {z : List E}

def Crossed (g : Stack (2^p)) (q : SparseRow E p) (a : Vector E (64*64)) : Prop :=
  ∀ b l : Fin 64, a.toArray.getD (64*b.val+l.val) 0 = ∑ j, stackBit g l j * entry q b j

def Bound (z : List E) (q : SparseRow E p) (w : Vector E (2^wordDim p)) : Prop :=
  ∀ j : Index p, w.toArray.getD j 0 = ∑ b : Fin 64, eqAt z b * entry q b j

theorem pairs_size (a : Vector E (64*64)) : Sized 6 (pairs a) := by
  intro t ht
  obtain ⟨b,rfl⟩ := List.mem_ofFn.mp ht
  simp

theorem word_size (g : Stack (2^p)) (z : List E) (w : Vector E (2^wordDim p)) :
    Sized (wordDim p) [(w.toArray,stackAt g (eqTable z))] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  simp [stackAt]

private theorem at_fin {n : Nat} (v : Array E) (x : List E) (h : 2^x.length = n) (hv : v.size = n) :
    mleA v x = ∑ i : Fin n, eqAt x i * v.getD i 0 := by
  rw [mleA_eq, multilinearEval_eq _ _ (by simp [hv,h]), h,
    Fin.sum_univ_eq_sum_range (fun i => eqAt x i * v.getD i 0)]
  simp only [getD_toList]

private theorem get_fn {n : Nat} (f : Fin n → E) (i : Fin n) :
    (Array.ofFn f).getD i 0 = f i := by simp [Array.getD_eq_getD_getElem?]

theorem bit_start (h : Crossed g q a) : claim (pairs a) = lhs g q := by
  rw [claim,pairs,List.map_ofFn,List.sum_ofFn,lhs_eq]
  apply sum_congr rfl
  intro b _
  simp only [Function.comp_apply,inner,Array.size_ofFn]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [get_fn,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  exact h b b

private theorem stack_at (g : Stack (2^p)) (hz : z.length = 6) (j : Index p) :
    (stackAt g (eqTable z)).getD j 0 = ∑ l : Fin 64, eqAt z l * stackBit g l j := by
  rw [stackAt,get_fn,sumRange_eq,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  rw [getD_toList,toList_eqTable,eqKernel_getD,ite_eq_left (show l.val < 2^z.length by rw [hz]; exact l.isLt)]
  simp [stackBit,bitE,mul_ite]

private theorem bit_end (h : Crossed g q a) (hz : z.length = 6) :
    atPoint (pairs a) z = ∑ b : Fin 64, eqAt z b *
      ∑ l : Fin 64, eqAt z l * ∑ j, stackBit g l j * entry q b j := by
  have len : 2^z.length = 64 := by rw [hz]; rfl
  rw [atPoint,pairs,List.map_ofFn,List.sum_ofFn]
  apply sum_congr rfl
  intro b _
  simp only [Function.comp_apply]
  rw [at_fin _ _ len (Array.size_ofFn ..),at_fin _ _ len (Array.size_ofFn ..)]
  simp only [get_fn,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true,h _ _]

/-- Contracting both factors in the six bit coordinates commutes with the
    sum over physical words. No address challenge has been taken yet. -/
theorem handoff (hc : Crossed g q a) (hz : z.length = 6) (hw : Bound z q w) :
    atPoint (pairs a) z = claim [(w.toArray,stackAt g (eqTable z))] := by
  rw [bit_end hc hz]
  simp only [claim,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,inner,
    Vector.size_toArray]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [hw _,stack_at g hz,mul_sum,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro b _
  ring

theorem terminal_length (g : Stack (2^p)) (r : List E) : (terminal g r).length = 64 := by
  simp [terminal]

private theorem terminal_read (g : Stack (2^p)) (r : List E) (hr : r.length = wordDim p)
    (k : Fin 64) : (terminal g r).getD k 0 = ∑ j : Index p, eqAt r j * stackBit g k j := by
  rw [terminal,read_ofFn,sumRange_eq,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have lt : j.val < 2^p * 65536 := (word_count p) ▸ j.isLt
  have size : j.val < 2^r.length := by rw [hr]; exact j.isLt
  rw [getD_toList,toList_eqTable,eqKernel_getD,ite_eq_left size]
  rw [stackBit,bitE,mul_ite,mul_one,mul_zero]
  simp only [Bridge.MatrixBinding.wordView,lt,dite_true]
  rfl

theorem terminal_true (g : Stack (2^p)) (r : List E) (hr : r.length = wordDim p) :
    slicesTrue (p+10) (fun j => K.ofLane (Bridge.MatrixBinding.wordView g j)) r (terminal g r) := by
  have he : p+10+6 = wordDim p := by unfold wordDim; omega
  refine ⟨hr.trans he.symm,terminal_length _ _,?_⟩
  intro k hk
  rw [he,terminal_read g r hr ⟨k,hk⟩,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  have lt : j.val < 2^p * 65536 := (word_count p) ▸ j.isLt
  simp only [stackBit,read,Bridge.MatrixBinding.wordView,lt,dite_true]
  rfl

private theorem stack_end (g : Stack (2^p)) (hz : z.length = 6)
    (r : List E) (hr : r.length = wordDim p) :
    mleA (stackAt g (eqTable z)) r =
      LeanVM.Protocol.Verifier.dot (LeanVM.Protocol.Verifier.eqKernel z) (terminal g r) := by
  have ls := terminal_length g r
  have eq := dot_eqKernel z (terminal g r) (by rw [hz,ls]; decide)
  have full : (LeanVM.Protocol.Verifier.eqKernel z).length = 64 := by
    rw [LeanVM.Protocol.Verifier.eqKernel_length,hz]; rfl
  rw [ls,List.take_of_length_le full.le,← Fin.sum_univ_eq_sum_range] at eq
  rw [eq,at_fin _ _ (show 2^r.length = 2^wordDim p by rw [hr]) (by simp [stackAt])]
  simp only [stack_at g hz,terminal_read g r hr,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm]

theorem word_end (g : Stack (2^p)) (hz : z.length = 6) (hw : Bound z q w)
    (r : List E) (hr : r.length = wordDim p) :
    atPoint [(w.toArray,stackAt g (eqTable z))] r =
      coefficient (fun i => (z++r).getD i.val 0) q *
        LeanVM.Protocol.Verifier.dot (LeanVM.Protocol.Verifier.eqKernel z) (terminal g r) := by
  simp only [atPoint,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [stack_end g hz r hr,coefficient_split _ _ _ hz hr,
    at_fin _ _ (show 2^r.length = 2^wordDim p by rw [hr]) (by simp)]
  simp only [hw _]

end MldsaGkr.Prover.Linear
