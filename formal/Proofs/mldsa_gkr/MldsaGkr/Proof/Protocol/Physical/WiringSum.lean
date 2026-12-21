import MldsaGkr.Proof.Protocol.WiringSum
import MldsaGkr.Proof.Protocol.Physical.NativeParts
import MldsaGkr.Proof.Protocol.Physical.BoundaryMatrix
import MldsaGkr.Proof.Protocol.Physical.MatrixLayout

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear TerminalDraw
open MldsaGkr.Bridge MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
open Profiles (Variant)
open Verifier.Sets (params)
open Bridge.Sets (slots)
variable (V : Variant)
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

private theorem head_mask (c : Nat) (hc : c ≤ 64) (F : Nat → Nat → E) :
    (∑ j : Fin 2048, if j.val/32<c ∧ j.val%32<25 then F (j.val/32) (j.val%32) else 0) =
      ∑ h ∈ range c, ∑ l ∈ range 25, F h l := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j/32<c ∧ j%32<25 then F (j/32) (j%32) else 0) 2048]
  rw [range_blocks 64 32]
  rw [←truncate_sum 64 c hc (fun h => ∑ l ∈ range 25, F h l)]
  apply sum_congr rfl
  intro h _
  by_cases lt : h<c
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
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=17)
    (rhs : Bool) :
    (fun i w => evalSide rhs x (wordRow p i w)) = nativeWord rhs z y wd := by
  funext i w
  simp only [side_word x z y wd split hz hy hw,nativeWord,bitWeight_eq]

theorem lit_side {p} (x : Fin (roundCount p) → E) (rhs : Bool) :
    (fun c => evalSide rhs x (literalRow p c)) = nativeLit rhs := by
  funext c
  exact eval_constant x rhs (eOfNat c)

theorem folded_heads {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=17)
    (rhs : Bool) (n : Nat) (d : Verifier.Digest) (os k cs) (tau pos : List E) (ht : tau.length=20)
    (hp : pos.length=p) (th : Array E) :
    th.getD 17 0 * evalSide rhs x (termRow (publicRows V n p d os k cs) (fun i => (tau++pos).getD i.val 0) (.wiring 17)) =
      ∑ i ∈ range (2^p), ((Verifier.Sets.heads V).zipIdx.map fun (t,h) => ∑ l ∈ range 25,
        headElem V n p th tau pos (nativeWord rhs z y wd) (nativeLit rhs) i t h l).sum := by
  let c := (Verifier.Sets.heads V).length
  have hc : c ≤ 64 := by unfold c; cases V <;> decide +kernel
  let M := evalSide rhs x
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  let term := headElem V n p th tau pos w lit
  let val := fun i h l => w i (Verifier.Sets.iw V ((Verifier.Sets.heads V).getD h 0) l) + Keccak.SetsLinear.Native.block (·+·) V n p i ((Verifier.Sets.heads V).getD h 0) l w lit
  have word := word_side x z y wd split hz hy hw rhs
  have litEq := lit_side x rhs
  have hv (i : Fin (2^p)) (j : Fin 2048) (active : j.val/32<c ∧ j.val%32<25) : M (headRow V n p i j) = val i (j.val/32) (j.val%32) := by
    unfold c at active
    simp only [headRow,ite_eq_left active]
    rw [map_add,map_block,word,litEq]
    exact congrArg (· + _) (congrFun (congrFun word _ ) _)
  change th.getD 17 0 * M (foldRows (d:=11) (by decide) (fun i => (tau++pos).getD i.val 0) (headRow V n p)) = _
  let H := fun i : Nat => ((Verifier.Sets.heads V).zipIdx.map fun (v : Nat × Nat) => ∑ l ∈ range 25, term i v.1 v.2 l).sum
  rw [unfold_foldRows _ tau pos ht hp,mul_sum]
  change _ = ∑ i ∈ range (2^p), H i
  rw [←Fin.sum_univ_eq_sum_range H (2^p)]
  apply sum_congr rfl
  intro i _
  let F := fun h l => th.getD 17 0 * eqAt pos i * eqAt (tau.take 11) (l+32*h) * val i h l
  rw [mul_sum]
  calc
    _ = ∑ j : Fin 2048, if j.val/32<c ∧ j.val%32<25 then F (j.val/32) (j.val%32) else 0 := by
      apply sum_congr rfl
      intro j _
      split_ifs with active
      · change _ * (_ * _ * M (headRow V n p i j)) = _
        rw [hv i j active]
        simp only [F,show j.val%32+32*(j.val/32)=j.val by lia]
        ring
      · simp [headRow,show ¬(j.val/32 < (Verifier.Sets.heads V).length ∧ j.val%32 < 25) from active]
    _ = _ := head_mask c hc F
    _ = _ := by
      change _ = ((Verifier.Sets.heads V).zipIdx.map fun (t,h) => ∑ l ∈ range 25, term i t h l).sum
      rw [zip_values (Verifier.Sets.heads V) 0 (show (Verifier.Sets.heads V).length=c by rfl) (fun t h => ∑ l ∈ range 25, term i t h l),
        ←Fin.sum_univ_eq_sum_range (fun h => ∑ l ∈ range 25, F h l) c]
      apply sum_congr rfl
      intro h _
      apply sum_congr rfl
      intro l hl
      have lt := mem_range.mp hl
      have fit : l+32*h.val<2^(tau.take 11).length := by simp [ht]; have := h.isLt; lia
      have posfit : i.val<2^pos.length := by simp [hp]
      simp only [F,term,headElem,kernelTap_eq,ite_eq_left posfit,ite_eq_left fit,val]

theorem folded_digest {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=17)
    (rhs : Bool) (n : Nat) (d : Verifier.Digest) (os k cs) (tau pos : List E) (ht : tau.length=20)
    (hp : pos.length=p) (th : Array E) :
    th.getD 18 0 * evalSide rhs x (termRow (publicRows V n p d os k cs) (fun i => (tau++pos).getD i.val 0) (.wiring 18)) =
      ∑ l ∈ range 4, digElem V d th tau pos (nativeWord rhs z y wd) (nativeLit rhs) l := by
  let M := evalSide rhs x
  let w := nativeWord rhs z y wd
  let lit := nativeLit rhs
  have wdEq := word_side x z y wd split hz hy hw rhs
  have litEq := lit_side x rhs
  change th.getD 18 0 * M (foldRows (d:=2) (by decide) (fun i => (tau++pos).getD i.val 0)
    (fun i j => if i.val=0 then digestRow V p d j else 0)) = _
  rw [unfold_foldRows _ tau pos ht hp,sum_comm,mul_sum,←Fin.sum_univ_eq_sum_range (digElem V d th tau pos w lit) 4]
  apply sum_congr rfl
  intro l _
  have use (i : Fin (2^p)) :
      eqAt pos i * eqAt (tau.take 2) l * M (if i.val=0 then digestRow V p d l else 0) =
      if i=0 then eqAt pos 0 * eqAt (tau.take 2) l * M (digestRow V p d l) else 0 := by
    by_cases e : i=0
    · subst i; simp
    · simp [e,show i.val≠0 from fun h => e (Fin.ext h)]
  change th.getD 18 0 * (∑ i : Fin (2^p), eqAt pos i * eqAt (tau.take 2) l *
    M (if i.val=0 then digestRow V p d l else 0)) = _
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
end MldsaGkr.Proof.Protocol.Physical
