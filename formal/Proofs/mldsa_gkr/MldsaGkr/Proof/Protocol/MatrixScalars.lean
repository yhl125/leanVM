import MldsaGkr.Proof.Protocol.WiringSum
import MldsaGkr.Proof.Protocol.MatrixTerms
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction LinearConsistency KeccakGkr TerminalDraw
open MldsaGkr.Bridge MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem constraintRows_matrix {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) (tau pos : List E) (ht : tau.length=20) (hp : pos.length=p) (th : Array E) :
    (if rhs then rawConstraint rhs (localBit rhs z wd) th tau else
      eqEval pos y * rawConstraint rhs (localBit rhs z wd) th tau) =
    (flatSchedules.map fun (f,id,_) => th.getD id 0 * evalSide rhs x (foldRows (local_le f)
      (fun i => (tau++pos).getD i.val 0) (familyRow f))).sum := by
  let bit := localBit rhs z wd
  let one : E := if rhs then 1 else 0
  let w := fun i : Fin (2^p) => localWeight rhs y i
  have row (f : ConstraintWiring.Family) : evalSide rhs x (foldRows (local_le f)
      (fun i => (tau++pos).getD i.val 0) (familyRow f)) = (if rhs then 1 else eqEval pos y)*familyAt tau bit one f := by
    rw [eval_fold_pins f _ tau pos ht hp bit w one (eval_cell x z y wd split hz hy hw rhs),
      eval_position pos y hp hy rhs]
    · rfl
    · intro i
      cases rhs <;> simp [eval_constant,w,localWeight,one]
  simp_rw [row]
  rw [constraintRows_sum rhs _ th tau ht]
  cases rhs
  · simp only [Bool.false_eq_true,ite_false]
    rw [←List.sum_map_mul_left flatSchedules (fun (f,k,_) => th.getD k 0 * familyAt tau (localBit false z wd) 0 f) (eqEval pos y)]
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨f,k,b⟩ _
    dsimp only
    change _ = th.getD k 0 * (eqEval pos y * familyAt tau (localBit false z wd) 0 f)
    ring
  · simp only [ite_true,one_mul]; rfl

theorem opening_side {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) (o : RowOpening) (ho : o.position.length=p) :
    nativeOpening rhs y (localBit rhs z wd) o = evalSide rhs x (openingRow o) := by
  cases rhs
  case true => exact (opening_rhs o).symm
  case false =>
    rw [nativeOpening]
    change eqEval o.position y * sumE _ = coefficient x (openingRow o)
    rw [opening_kernel x z y wd split hz hy hw o ho,LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum]
    apply congrArg (eqEval o.position y * ·)
    rw [zip_values (eqKernel o.point) 0 (eqKernel_length _) (fun v l => v*localBit false z wd (o.base+l)),
      ←Fin.sum_univ_eq_sum_range (fun j => eqAt o.point j * (kernelTap wd ((o.base+j)/64) * kernelTap z ((o.base+j)%64)))]
    apply sum_congr rfl
    intro i _
    simp only [eqKernel_getD,ite_eq_left i.isLt,localBit,Bool.false_eq_true,ite_false]

theorem openings_matrix {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=16)
    (rhs : Bool) (os : List RowOpening) (ho : openingShape p os) (th : Array E) :
    (os.zipIdx.map fun (o,j) => th.getD (45+j) 0 * nativeOpening rhs y (localBit rhs z wd) o).sum =
      ∑ j : Fin 615, th.getD (45+j.val) 0 * evalSide rhs x (openingRow (os.getD j noOpening)) := by
  rw [zip_values os noOpening ho.1 (fun o j => th.getD (45+j) 0 * nativeOpening rhs y (localBit rhs z wd) o)]
  apply sum_congr rfl
  intro j _
  rw [opening_side x z y wd split hz hy hw rhs _ (ho.2 _ ?_)]
  rw [List.getD_eq_getElem _ _ (by rw [ho.1]; exact j.isLt)]
  exact List.getElem_mem ..

theorem families_matrix {h} (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=4+h) (hw : wd.length=16)
    (rhs : Bool) (vs : List InputsMsg) (shape : List.Forall₂ (boundaryShape (4+h)) families vs) (th : Array E) :
    (vs.zipIdx.map fun ((c,ts),f) => rawBoundary rhs (localBit rhs z wd) (4+h) f y th c ts).sum =
      (∑ f : Fin 3, ∑ t : Fin 8, th.getD (660+8*f.val+t.val) 0 *
        evalSide rhs x (inputRowAt (4+h) (bfFamily f) (vs.getD f.val noInput) t.val)) +
      th.getD 684 0 * evalSide rhs x (inputRowAt (4+h) .pw (vs.getD 3 noInput) 0) := by
  obtain ⟨b8,s₁,h8,r₁,e⟩ := List.forall₂_cons_left_iff.mp shape
  subst vs
  obtain ⟨b4,s₂,h4,r₂,e⟩ := List.forall₂_cons_left_iff.mp r₁
  subst s₁
  obtain ⟨b1,s₃,h1,r₃,e⟩ := List.forall₂_cons_left_iff.mp r₂
  subst s₂
  obtain ⟨pw,s₄,hp,r₄,e⟩ := List.forall₂_cons_left_iff.mp r₃
  subst s₃
  have nil : s₄ = [] := List.forall₂_nil_left_iff.mp r₄
  subst s₄
  let F := fun f : Fin 3 => ∑ t : Fin 8, th.getD (660+8*f.val+t.val) 0 *
    evalSide rhs x (inputRowAt (4+h) (bfFamily f) ([b8,b4,b1,pw].getD f.val noInput) t.val)
  let B := fun (f : Nat) (v : InputsMsg) => rawBoundary rhs (localBit rhs z wd) (4+h) f y th v.1 v.2
  change B 0 b8 + (B 1 b4 + (B 2 b1 + (B 3 pw + 0))) = (∑ f, F f) + _
  have a0 : B 0 b8 = F 0 := boundary_bf rhs x z y wd split hz hy hw 0 _ _ h8
  have a1 : B 1 b4 = F 1 := boundary_bf rhs x z y wd split hz hy hw 1 _ _ h4
  have a2 : B 2 b1 = F 2 := boundary_bf rhs x z y wd split hz hy hw 2 _ _ h1
  have a3 := boundary_pw rhs x z y wd split hz hy hw th pw hp
  change B 3 pw = _ at a3
  rw [a0,a1,a2,a3,Fin.sum_univ_three]
  simp only [add_zero,add_assoc]
  rfl

end
end MldsaGkr.Proof.Protocol

