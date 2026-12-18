import MldsaGkr.Proof.Protocol.NativeParts
import MldsaGkr.Proof.Protocol.BoundaryMatrix
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency KeccakGkr TerminalDraw
open MldsaGkr.Bridge MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

private theorem truncate_sum (n k : Nat) (hk : k≤n) (F : Nat → E) :
    (∑ i ∈ range n, if i<k then F i else 0) = ∑ i ∈ range k, F i := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [sum_range_add]
  simp only [Nat.not_lt_of_ge (Nat.le_add_right k _),ite_false,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi]

private theorem head_mask (F : Nat → Nat → E) :
    (∑ j : Fin 1024, if j.val/32<22 ∧ j.val%32<25 then F (j.val/32) (j.val%32) else 0) =
      ∑ h ∈ range 22, ∑ l ∈ range 25, F h l := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j/32<22 ∧ j%32<25 then F (j/32) (j%32) else 0) 1024]
  rw [range_blocks 32 32]
  rw [←truncate_sum 32 22 (by decide) (fun h => ∑ l ∈ range 25, F h l)]
  apply sum_congr rfl
  intro h _
  by_cases lt : h<22
  · rw [ite_eq_left lt,←truncate_sum 32 25 (by decide) (F h)]
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    simp [show (32*h+j)/32=h by lia,show (32*h+j)%32=j by lia,lt]
  · rw [ite_eq_right lt]
    apply sum_eq_zero
    intro j hj
    have := mem_range.mp hj
    simp [show (32*h+j)/32=h by lia,lt]

theorem word_side {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) :
    (fun i w => evalSide rhs x (wordRow p i w)) = nativeWord rhs z y wd := by
  funext i w
  simp only [side_word x z y wd split hz hy hw,nativeWord,bitWeight_eq]

theorem lit_side {p} (x : Fin (roundCount p) → E) (rhs : Bool) :
    (fun c => evalSide rhs x (literalRow p c)) = nativeLit rhs := by
  funext c
  exact eval_constant x rhs (eOfNat c)

theorem folded_heads {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) (n : Nat) (d : Verifier.Digest) (os k cs) (tau pos : List E) (ht : tau.length=20)
    (hp : pos.length=p) (th : Array E) :
    th.getD 17 0 * evalSide rhs x (termRow (publicRows n p d os k cs) (fun i => (tau++pos).getD i.val 0) (.wiring 17)) =
      ∑ i ∈ range (2^p), (heads.zipIdx.map fun (t,h) => ∑ l ∈ range 25,
        headElem n p th tau pos (nativeWord rhs z y wd) (nativeLit rhs) i t h l).sum := by
  let M := evalSide rhs x
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  let term := headElem n p th tau pos w lit
  let val := fun i h l => w i (iw (heads.getD h 0) l) + Native.block (·+·) n p i (heads.getD h 0) l w lit
  have word := word_side x z y wd split hz hy hw rhs
  have litEq := lit_side x rhs
  have hv (i : Fin (2^p)) (j : Fin 1024) : M (headRow n p i j) = val i (j.val/32) (j.val%32) := by
    rw [headRow,map_add,map_block,word,litEq]
    exact congrArg (· + _) (congrFun (congrFun word _ ) _)
  simp only [termRow,wiring_slot_family.2.1]
  let H := fun i : Nat => (heads.zipIdx.map fun (v : Nat × Nat) => ∑ l ∈ range 25, term i v.1 v.2 l).sum
  rw [unfold_foldRows _ tau pos ht hp,mul_sum]
  change _ = ∑ i ∈ range (2^p), H i
  rw [←Fin.sum_univ_eq_sum_range H (2^p)]
  apply sum_congr rfl
  intro i _
  let F := fun h l => th.getD 17 0 * eqAt pos i * eqAt (tau.take 10) (l+32*h) * val i h l
  rw [mul_sum]
  calc
    _ = ∑ j : Fin 1024, if j.val/32<22 ∧ j.val%32<25 then F (j.val/32) (j.val%32) else 0 := by
      apply sum_congr rfl
      intro j _
      split_ifs with active
      · change _ * (_ * _ * M (headRow n p i j)) = _
        rw [hv]
        simp only [F,show j.val%32+32*(j.val/32)=j.val by lia]
        ring
      · simp
    _ = _ := head_mask F
    _ = _ := by
      change _ = (heads.zipIdx.map fun (t,h) => ∑ l ∈ range 25, term i t h l).sum
      rw [zip_values heads 0 (show heads.length=22 by decide) (fun t h => ∑ l ∈ range 25, term i t h l),
        ←Fin.sum_univ_eq_sum_range (fun h => ∑ l ∈ range 25, F h l) 22]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro l hl
      have lt := mem_range.mp hl
      have fit : l+32*h.val<2^(tau.take 10).length := by simp [ht]; have := h.isLt; lia
      have posfit : i.val<2^pos.length := by simp [hp]
      simp only [F,term,headElem,kernelTap_eq,ite_eq_left posfit,ite_eq_left fit,val]

theorem folded_digest {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) (n : Nat) (d : Verifier.Digest) (os k cs) (tau pos : List E) (ht : tau.length=20)
    (hp : pos.length=p) (th : Array E) :
    th.getD 18 0 * evalSide rhs x (termRow (publicRows n p d os k cs) (fun i => (tau++pos).getD i.val 0) (.wiring 18)) =
      ∑ l ∈ range 4, digElem d th tau pos (nativeWord rhs z y wd) (nativeLit rhs) l := by
  let M := evalSide rhs x
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  have wdEq := word_side x z y wd split hz hy hw rhs
  have litEq := lit_side x rhs
  simp only [termRow,wiring_slot_family.2.2.1]
  rw [unfold_foldRows _ tau pos ht hp,sum_comm,mul_sum,←Fin.sum_univ_eq_sum_range (digElem d th tau pos w lit) 4]
  apply sum_congr rfl
  intro l _
  have use (i : Fin (2^p)) :
      eqAt pos i * eqAt (tau.take 2) l * M (if i.val=0 then digestRow p d l else 0) =
      if i=0 then eqAt pos 0 * eqAt (tau.take 2) l * M (digestRow p d l) else 0 := by
    by_cases e : i=0
    · subst i; simp
    · simp [e,show i.val≠0 from fun h => e (Fin.ext h)]
  change th.getD 18 0 * (∑ i : Fin (2^p), eqAt pos i * eqAt (tau.take 2) l *
    M (if i.val=0 then digestRow p d l else 0)) = _
  simp_rw [use]
  simp only [sum_ite_eq',mem_univ,ite_true,digestRow,map_add]
  rw [congrFun (congrFun wdEq _ ) _,congrFun litEq _]
  have lo : (0:Nat) < 2^pos.length := Nat.two_pow_pos _
  have ll : l.val < 2^(tau.take 2).length := by simp [ht]
  simp only [digElem,kernelTap_eq,ite_eq_left lo,ite_eq_left ll]
  have dg : d[l.val]! = d[l] := by simp [getElem!_pos]
  rw [dg]
  ring

end
end MldsaGkr.Proof.Protocol

