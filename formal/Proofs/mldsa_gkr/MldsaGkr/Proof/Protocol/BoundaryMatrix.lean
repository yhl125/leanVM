import MldsaGkr.Proof.Protocol.BoundaryStages
import MldsaGkr.Proof.Protocol.NativeBF
import MldsaGkr.Proof.Protocol.LinearEntry
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open MldsaGkr.Bridge.PhysicalGadgets
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

theorem zip_values {A : Type} (xs : List A) (d : A) {k} (hl : xs.length=k) (F : A → Nat → E) :
    (xs.zipIdx.map (fun (v,i) => F v i)).sum = ∑ i : Fin k, F (xs.getD i.val d) i.val := by
  rw [←List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [hl]
  · intro i hi hj
    have lt : i<xs.length := by simpa using hi
    simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,Nat.zero_add,
      List.getD_eq_getElem _ _ lt]

private theorem public_targets {k} (th : Array E) (first : Nat) (c : GadgetClaim)
    (xs : List E) (len : xs.length=k) : publicTargets th first c xs =
      ∑ i : Fin k, th.getD (first+i.val) 0*(xs.getD i.val 0+claimW c 0*sumE c.mu) := by
  rw [publicTargets,LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]
  exact zip_values xs 0 len (fun t i => th.getD (first+i) 0*(t+claimW c 0*sumE c.mu))

private theorem member_list (f : Fin 3) : nativeMembers f.val =
    List.ofFn (fun m : Fin (2^memberBits (bfFamily f)) => (member (bfIndex (bfFamily f)) m).val) := by
  fin_cases f <;> rfl

private theorem member_sum (f : Fin 3) (pt : List E) (len : pt.length=10+memberBits (bfFamily f))
    (F : Nat → E → E) :
    (((nativeMembers f.val).zip (eqKernel (pt.drop 10))).map (fun (a,w) => F a w)).sum =
      ∑ m : Fin (2^memberBits (bfFamily f)), F (member (bfIndex (bfFamily f)) m) (eqAt (pt.drop 10) m) := by
  have hl : (pt.drop 10).length=memberBits (bfFamily f) := by simp [len]
  rw [member_list,←List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp [eqKernel_length,hl]
  · intro i hi hj
    have lt : i<2^memberBits (bfFamily f) := by simpa using hj
    simp only [List.getElem_map,List.getElem_zip,List.getElem_ofFn]
    congr 1
    have fit : i < (eqKernel (pt.drop 10)).length := by simpa [eqKernel_length,hl] using lt
    rw [← List.getD_eq_getElem _ 0 fit,eqKernel_getD]
    simp [hl,lt]

private theorem bf_inner (c : GadgetClaim) (one : E) (bit : Nat → E) (pt : List E)
    (len : 7 ≤ pt.length) (pi t : Nat) (m a : E) :
    (∑ side ∈ range 2, ∑ j ∈ range 128, m*a*(eqKernel (pt.take 7)).toArray.getD j 0 * bfSide c one bit pi t j side) =
      a*(m * ∑ j ∈ range 128, eqAt (pt.take 7) j * bfAt c one bit pi t j) := by
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have weight := kernelTap_eq (pt.take 7) j
  have fit : j<2^(pt.take 7).length := by simpa [len] using mem_range.mp hj
  rw [ite_eq_left fit] at weight
  change (∑ s ∈ range 2, m*a*kernelTap (pt.take 7) j*bfSide c one bit pi t j s) = _
  rw [weight,←mul_sum]
  change m*a*eqAt (pt.take 7) j*bfAt c one bit pi t j = _
  ring

theorem boundary_bf {h} (rhs : Bool) (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=4+h) (hw : wd.length=16)
    (f : Fin 3) (th : Array E) (v : InputsMsg) (hc : boundaryShape (4+h) (bfFamily f) v) :
    rawBoundary rhs (localBit rhs z wd) (4+h) f y th v.1 v.2 =
      ∑ t : Fin 8, th.getD (660+8*f.val+t.val) 0 * evalSide rhs x (inputRowAt (4+h) (bfFamily f) v t.val) := by
  let c := v.1
  let pt := c.point.drop (4+h-4)
  let bit := stageBitAt rhs c (4+h) y (localBit rhs z wd)
  let one := stageOne rhs c
  let a := fun t : Nat => th.getD (660+8*f.val+t) 0
  have bf : bfFamily f ≠ .pw := by fin_cases f <;> intro eq <;> cases eq
  have stage_ne : stage (bfFamily f) ≠ .pw := by fin_cases f <;> decide
  have ch : c.point.length = h+10+memberBits (bfFamily f) := by simpa [c,show 4+h-4=h by lia] using hc.1
  have len : pt.length = 10+memberBits (bfFamily f) := by simp [pt,ch,show 4+h-4=h by lia]; lia
  have vt : v.2.length=8 := by simpa [stage_ne] using hc.2.2
  rw [bf_native rhs _ _ _ (by have := f.isLt; lia)]
  dsimp only
  let term := fun (t pi : Nat) (m : E) => ∑ s ∈ range 2, ∑ j ∈ range 128,
    m*a t*(eqKernel (pt.take 7)).toArray.getD j 0*bfSide c one bit pi t j s
  let members := (nativeMembers f).zip (eqKernel (pt.drop 10))
  have live (t : Nat) : (members.map (fun (pi,m) => term t pi m)).sum =
      a t * bfStage pt (bfFamily f) c one bit t := by
    unfold members
    rw [member_sum f pt len (term t),bfStage,mul_sum]
    exact sum_congr rfl fun _ _ => bf_inner _ _ _ _ (by lia) _ _ _ _
  change (if rhs then publicTargets th (660+8*f.val) c v.2 else 0) +
    (∑ t ∈ range 8, (members.map (fun (pi,m) => term t pi m)).sum) = _
  simp_rw [live]
  have targets : (if rhs then publicTargets th (660+8*f.val) c v.2 else 0) =
      ∑ t : Fin 8, a t * ((if rhs then v.2.getD t 0 else 0)+claimW c 0*one) := by
    cases rhs
    · simp [one,stageOne]
    · exact public_targets th _ _ _ vt
  rw [targets,←Fin.sum_univ_eq_sum_range (fun t => a t * bfStage pt (bfFamily f) c one bit t),←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  rw [←mul_add,inputRowAt,eval_bf_row rhs x z y wd split hz hy hw (bfFamily f) bf _ _ t ch hc.2.1]
  simp only [pt,show 4+h-4=h by lia,one,c,bit,a]

private theorem pw_zero (pt : List E) (c : GadgetClaim) : pwStage pt c (fun _ => 0) = 0 := by
  simp [pwStage,pwAt]

theorem boundary_pw {h} (rhs : Bool) (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=4+h) (hw : wd.length=16)
    (th : Array E) (v : InputsMsg) (hc : boundaryShape (4+h) .pw v) :
    rawBoundary rhs (localBit rhs z wd) (4+h) 3 y th v.1 v.2 =
      th.getD 684 0 * evalSide rhs x (inputRowAt (4+h) .pw v 0) := by
  have ch : v.1.point.length=h+10 := by simpa [memberBits,show 4+h-4=h by lia] using hc.1
  have vt : v.2.length=1 := by simpa [stage] using hc.2.2
  rw [pw_native,inputRowAt,eval_pw_row rhs x z y wd split hz hy hw _ _ ch hc.2.1]
  let pt := v.1.point.drop (4+h-4)
  cases rhs with
  | true =>
    have zero : stageBitAt true v.1 (4+h) y (localBit true z wd) = fun _ => 0 := by funext a; simp [stageBitAt]
    rw [zero,pw_zero,public_targets _ _ _ _ vt,Fin.sum_univ_one]
    simp [stageOne]
  | false =>
    let bit := stageBitAt false v.1 (4+h) y (localBit false z wd)
    have al : (pt.take 8).length=8 := by simp [pt,ch,show 4+h-4=h by lia]
    have bl : (pt.drop 8).length=2 := by simp [pt,ch,show 4+h-4=h by lia]
    change (∑ l ∈ range (eqKernel (pt.drop 8)).toArray.size, ∑ j ∈ range (eqKernel (pt.take 8)).toArray.size,
      th.getD 684 0 * kernelTap (pt.drop 8) l * kernelTap (pt.take 8) j * pwAt v.1 bit l j) = _
    rw [←show v.1.point.drop (4+h-4) = v.1.point.drop h by rw [show 4+h-4=h by lia]]
    simp only [List.size_toArray,eqKernel_length,al,bl,Nat.reducePow,stageOne,Bool.false_eq_true,ite_false,mul_zero,add_zero,zero_add,pwStage,mul_sum]
    apply sum_congr rfl
    intro l hl
    apply sum_congr rfl
    intro j hj
    rw [kernelTap_eq,kernelTap_eq]
    simp only [al,bl,Nat.reducePow,mem_range.mp hl,mem_range.mp hj,ite_true]
    ring

end
end MldsaGkr.Proof.Protocol

