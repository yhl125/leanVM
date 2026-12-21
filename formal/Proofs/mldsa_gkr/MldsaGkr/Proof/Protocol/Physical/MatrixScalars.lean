import MldsaGkr.Proof.Protocol.MatrixScalars
import MldsaGkr.Proof.Protocol.Physical.WiringSum
import MldsaGkr.Proof.Protocol.Physical.MatrixTerms

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction Linear TerminalDraw
open MldsaGkr.Bridge MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
open Profiles (Variant layout)
open Verifier.Sets (flatIds boundaryStart)
variable (V : Variant)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem constraintRows_matrix {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=17)
    (rhs : Bool) (tau pos : List E) (ht : tau.length=20) (hp : pos.length=p) (th : Array E) :
    (if rhs then Verifier.Sets.flatTerm V rhs (localBit rhs z wd) th tau else
      eqEval pos y * Verifier.Sets.flatTerm V rhs (localBit rhs z wd) th tau) =
    (flatIds.map fun k => th.getD k 0 * evalSide rhs x (pinFold V
      (fun i => (tau++pos).getD i.val 0) k)).sum := by
  let bit := localBit rhs z wd
  let one : E := if rhs then 1 else 0
  have row (k : Nat) (hk : k ∈ flatIds) :
      evalSide rhs x (pinFold V (fun i => (tau++pos).getD i.val 0) k) =
        (if rhs then 1 else eqEval pos y) * familyAt V tau bit one k := by
    rw [pinFold,dite_eq_left hk,unfold_foldRows _ tau pos ht hp,←eval_position pos y hp hy rhs]
    simp only [familyRow,LocalWiring.row_eval V x z y wd split hz hy hw,familyAt,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    dsimp only [bit,one]
    ring
  rw [constraintRows_sum V rhs _ th tau ht]
  cases rhs
  · simp only [Bool.false_eq_true,ite_false]
    rw [←List.sum_map_mul_left flatIds (fun k => th.getD k 0 * familyAt V tau (localBit false z wd) 0 k) (eqEval pos y)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    rw [row k hk]
    simp only [bit,one,Bool.false_eq_true,ite_false]
    ring
  · simp only [ite_true]
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    simp only [row k hk,bit,one,ite_true,one_mul]

theorem opening_side {p} (x : Fin (roundCount p) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=17)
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
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=p) (hw : wd.length=17)
    (rhs : Bool) (os : List RowOpening) (ho : openingShape V p os) (th : Array E) :
    (os.zipIdx.map fun (o,j) => th.getD (45+j) 0 * nativeOpening rhs y (localBit rhs z wd) o).sum =
      ∑ j : Fin (layout V).openings, th.getD (45+j.val) 0 * evalSide rhs x (openingRow (os.getD j noOpening)) := by
  rw [zip_values os noOpening ho.1 (fun o j => th.getD (45+j) 0 * nativeOpening rhs y (localBit rhs z wd) o)]
  apply sum_congr rfl
  intro j _
  rw [opening_side x z y wd split hz hy hw rhs _ (ho.2 _ ?_)]
  rw [List.getD_eq_getElem _ _ (by rw [ho.1]; exact j.isLt)]
  exact List.getElem_mem ..

theorem families_matrix {h} (x : Fin (roundCount (4+h)) → E) (z y wd : List E)
    (split : List.ofFn x = z ++ (y ++ wd)) (hz : z.length=6) (hy : y.length=4+h) (hw : wd.length=17)
    (rhs : Bool) (vs : List InputsMsg) (shape : List.Forall₂ (boundaryShape (4+h)) Verifier.Sets.families vs) (th : Array E) :
    (vs.zipIdx.map fun ((c,ts),f) => Verifier.Sets.boundaryTerm V rhs (localBit rhs z wd) (4+h) f y th c ts).sum =
      (∑ f : Fin 3, ∑ t : Fin 8, th.getD (boundaryStart V f.val+t.val) 0 *
        evalSide rhs x (inputRowAt V (4+h) (bfFamily f) (vs.getD f.val noInput) t.val)) +
      th.getD (boundaryStart V 3) 0 * evalSide rhs x (inputRowAt V (4+h) .pointwise (vs.getD 3 noInput) 0) := by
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
  let F := fun f : Fin 3 => ∑ t : Fin 8, th.getD (boundaryStart V f.val+t.val) 0 *
    evalSide rhs x (inputRowAt V (4+h) (bfFamily f) ([b8,b4,b1,pw].getD f.val noInput) t.val)
  let B := fun (f : Nat) (v : InputsMsg) => Verifier.Sets.boundaryTerm V rhs (localBit rhs z wd) (4+h) f y th v.1 v.2
  change B 0 b8 + (B 1 b4 + (B 2 b1 + (B 3 pw + 0))) = (∑ f, F f) + _
  have a0 : B 0 b8 = F 0 := Family.boundary_bf V rhs x z y wd split hz hy hw 0 _ _ h8
  have a1 : B 1 b4 = F 1 := Family.boundary_bf V rhs x z y wd split hz hy hw 1 _ _ h4
  have a2 : B 2 b1 = F 2 := Family.boundary_bf V rhs x z y wd split hz hy hw 2 _ _ h1
  have a3 := Family.boundary_pw V rhs x z y wd split hz hy hw th pw hp
  change B 3 pw = _ at a3
  rw [a0,a1,a2,a3,Fin.sum_univ_three]
  simp only [add_zero,add_assoc]
  rfl

end
end MldsaGkr.Proof.Protocol.Physical
