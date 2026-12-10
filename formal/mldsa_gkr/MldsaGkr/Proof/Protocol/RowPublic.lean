import MldsaGkr.Proof.Protocol.RowPhysical
import MldsaGkr.Proof.Protocol.SelectionLayer
import MldsaGkr.Proof.Protocol.Projection
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction RowConstraints Sumcheck TerminalDraw
open MldsaGkr.Bridge.ConstraintWiring MldsaGkr.Bridge.MatrixRows MldsaGkr.Bridge.Records
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
open LeanVM.Protocol.EndToEnd.Front
noncomputable section
set_option maxRecDepth 20000

local macro "pubRow" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.rowPublic))
local macro "unfoldPub" : tactic => do
  let f := Lean.mkIdent (Lean.mkPrivateNameCore `MldsaGkr.Verifier.Rows `MldsaGkr.Verifier.rowPublic)
  `(tactic| unfold $f:ident)

def extraCols : ConstraintTable → Nat | .sb | .hd => 9 | _ => 0

private theorem public_fields (t : ConstraintTable) (j : Nat) :
    (pubRow t j).length = extraCols t + 2 ∧
    (pubRow t j).getD (extraCols t) 0 = FixedProjection.bitE (mask t j) ∧
    (pubRow t j).getD (extraCols t+1) 0 = eOfNat (tagWord t j) ∧
    ∀ k < extraCols t, (pubRow t j).getD k 0 = FixedProjection.bitE (publicBit t j k) := by
  unfoldPub
  cases t <;> dsimp only [extraCols,mask,tagWord]
  all_goals try exact ⟨rfl,rfl,rfl,by lia⟩
  all_goals refine ⟨rfl,rfl,rfl,?_⟩
  all_goals intro k hk
  all_goals simp (disch := simpa only [List.length_map,List.length_range] using hk) only
    [List.getD_eq_getElem?_getD,List.getElem?_append_left,List.getElem?_map,List.getElem?_range,
      Option.map_some,Option.getD_some,FixedProjection.bitE]

private theorem pub_len (t : ConstraintTable) (j : Nat) :
    (pubRow t j).length = (pubRow t 0).length :=
  (public_fields t j).1.trans (public_fields t 0).1.symm

def publicCols (t : ConstraintTable) (x : List E) : List E :=
  ((eqKernel x).zipIdx).foldl (fun a (w,j) =>
    List.zipWith (· + ·) a ((pubRow t j).map (w * ·))) (List.replicate (pubRow t 0).length 0)

private theorem pub_fold (t : ConstraintTable) (a : List E) (xs : List (E × Nat)) (len : a.length = (pubRow t 0).length) :
    let out := xs.foldl (fun a (w,j) => List.zipWith (· + ·) a ((pubRow t j).map (w * ·))) a
    out.length = a.length ∧ ∀ i, i < a.length → out.getD i 0 =
      a.getD i 0 + (xs.map fun (w,j) => w*(pubRow t j).getD i 0).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons q qs ih =>
    let next := List.zipWith (·+·) a ((pubRow t q.2).map (q.1*·))
    have nl : next.length = a.length := by simp [next,pub_len t q.2,len]
    have folded := ih next (nl.trans len)
    refine ⟨folded.1.trans nl,?_⟩
    intro i hi
    have hnext : i < next.length := nl ▸ hi
    have hpub : i < (pubRow t q.2).length := (pub_len t q.2).symm ▸ len ▸ hi
    rw [List.foldl_cons,folded.2 i hnext,List.map_cons,List.sum_cons]
    simp only [List.getD_eq_getElem _ _ hnext,next,List.getElem_zipWith,List.getElem_map,
      List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hpub,add_assoc]

theorem public_length (t : ConstraintTable) (x : List E) : (publicCols t x).length = (pubRow t 0).length :=
  (pub_fold t _ _ (List.length_replicate)).1.trans List.length_replicate

theorem public_get (t : ConstraintTable) (x : List E) (i : Nat) (hi : i < (pubRow t 0).length) :
    (publicCols t x).getD i 0 =
      ∑ j ∈ range (2^x.length), eqAt x j * (pubRow t j).getD i 0 := by
  let n := (pubRow t 0).length
  have len : (List.replicate n (0:E)).length = (pubRow t 0).length := List.length_replicate
  rw [publicCols,(pub_fold t _ _ len).2 i (len ▸ hi)]
  simp only [List.getD_eq_getElem _ _ (len ▸ hi),List.getElem_replicate,zero_add]
  let f : Fin (2^x.length) → E := fun j => eqAt x j
  have ker : eqKernel x = List.ofFn f := by
    apply List.ext_getElem
    · simp [eqKernel_length]
    · intro j hj hk
      rw [←List.getD_eq_getElem _ 0 hj,eqKernel_getD,ite_eq_left (by simpa only [List.length_ofFn] using hk),List.getElem_ofFn]
  rw [ker,indexed,List.map_ofFn,List.sum_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j : Nat => eqAt x j * (pubRow t j).getD i 0) _

theorem pub_interpolate {p} (t : ConstraintTable) (r : List E) (hl : r.length = dim p)
    (f : Nat → E) : MvPolynomial.eval (fun j : Fin (dim p) => r.getD j.val 0)
      (interpolate id (fun b => f (localRow t b))) =
    ∑ j ∈ range (2^(r.take (rho t)).length), eqAt (r.take (rho t)) j * f j := by
  have e := row_interpolate t (fun i : Fin (dim p) => r.getD i.val 0) (fun _ j => f j)
  rw [(row_points r hl t).1,(row_points r hl t).2] at e
  rw [e,compactEval,←sum_mul]
  have py : (r.drop 14).length = p := by simp [hl,dim]
  have unit : (∑ i : Fin (2^p), eqAt (r.drop 14) i) = 1 := by
    rw [Fin.sum_univ_eq_sum_range,←py]
    exact sum_eqAt _
  rw [unit,one_mul]

private theorem coord_sum {n} (r : Fin n → E) (j : Fin n) (c : E) :
    (∑ b : Bits n, weight r b * (if b j then c else 0)) = r j*c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    let w := fun k (v : Bool) => if v then r k else 1-r k
    change GadgetLayer.weighted w _ = _
    rw [GadgetLayer.weighted_cons]
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [Fin.cons_zero,Bool.false_eq_true,ite_false,ite_true,w,GadgetLayer.weighted,
        Fin.tail_def,mul_zero,sum_const_zero,zero_add,←sum_mul]
      change r 0 * ((∑ b : Bits n, weight (fun i => r i.succ) b) * c) = _
      rw [sumWeights,one_mul]
    · simp only [Fin.cons_succ,w,Bool.false_eq_true,ite_false,ite_true]
      change (1-r 0) * (∑ b : Bits n, weight (fun i => r i.succ) b * (if b j then c else 0)) +
        r 0 * (∑ b : Bits n, weight (fun i => r i.succ) b * (if b j then c else 0)) = _
      rw [ih]
      ring

def posWord (y : List E) := sumE (y.zipIdx.map fun (v,i) => eOfNat (2^(40+i)) * v)

theorem tag_interpolate {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (t : ConstraintTable)
    (r : List E) (hl : r.length = dim p) :
    MvPolynomial.eval (fun j => r.getD j.val 0) (committed (Protocol.rowPrior β cs) g t .tag) =
      β + (∑ j ∈ range (2^(r.take (rho t)).length), eqAt (r.take (rho t)) j * eOfNat (tagWord t j)) +
        posWord (r.drop 14) := by
  let v := fun i : Fin (dim p) => r.getD i.val 0
  let btag := fun b : Bits (dim p) => eOfNat (tagWord t (localRow t b))
  have tag := pub_interpolate t r hl (fun j => eOfNat (tagWord t j))
  rw [eval_interpolate] at tag
  change (∑ b, btag b * weight v b) = _ at tag
  unfold committed
  rw [eval_interpolate]
  change (∑ b : Bits (dim p), (β + btag b + ∑ j : Fin p,
       if b (j.natAdd 14) then eOfNat (2^(40+j.val)) else 0) * weight v b) = _
  simp only [add_mul,sum_add_distrib,←mul_sum,sumWeights,mul_one,tag]
  rw [add_right_inj,Finset.sum_congr rfl (fun b _ => mul_comm _ (weight v b))]
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [coord_sum]
  rw [posWord,←(row_points r hl t).2,indexed,List.map_ofFn,
    LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,List.sum_ofFn]
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem public_wire {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (t : ConstraintTable)
    (r : List E) (hl : r.length = dim p) (k : Nat) (hk : k < extraCols t) :
    MvPolynomial.eval (fun i => r.getD i.val 0) (committed (Protocol.rowPrior β cs) g t (.wire (.inr k))) =
      (publicCols t (r.take (rho t))).getD k 0 := by
  have hb : k < (pubRow t 0).length := by rw [(public_fields t 0).1]; lia
  rw [committed,public_get _ _ _ hb]
  exact (pub_interpolate t r hl (fun j => FixedProjection.bitE (publicBit t j k))).trans
    (sum_congr rfl fun j _ => congrArg (_ * ·) ((public_fields t j).2.2.2 k hk).symm)

theorem public_leaf {p} (β : E) (cs : List PointClaim) (g : Stack (2^p)) (t : ConstraintTable)
    (r : List E) (hl : r.length = dim p) :
    let pub := publicCols t (r.take (rho t))
    let ev := fun k => MvPolynomial.eval (fun i => r.getD i.val 0) (committed (Protocol.rowPrior β cs) g t k)
    ev .mask = pub.getD (pub.length-2) 0 ∧
    ev .tag = β + pub.getD (pub.length-1) 0 + posWord (r.drop 14) := by
  dsimp only
  rw [public_length,(public_fields t 0).1,Nat.add_sub_cancel,
    show extraCols t + 2 - 1 = extraCols t + 1 by lia]
  have hm : extraCols t < (pubRow t 0).length := by rw [(public_fields t 0).1]; lia
  have ht : extraCols t+1 < (pubRow t 0).length := by rw [(public_fields t 0).1]; lia
  rw [public_get _ _ _ hm,public_get _ _ _ ht,tag_interpolate β cs g t r hl]
  constructor
  · exact (pub_interpolate t r hl (fun j => FixedProjection.bitE (mask t j))).trans
      (sum_congr rfl fun j _ => congrArg (_ * ·) (public_fields t j).2.1.symm)
  · exact congrArg (fun v => β+v+_) (sum_congr rfl fun j _ =>
      congrArg (_ * ·) (public_fields t j).2.2.1.symm)

end
end MldsaGkr.Proof.Protocol

