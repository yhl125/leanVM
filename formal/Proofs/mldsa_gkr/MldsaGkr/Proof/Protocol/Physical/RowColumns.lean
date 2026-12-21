import MldsaGkr.Proof.Protocol.Physical.RowGeometry
import MldsaGkr.Proof.Protocol.Physical.LinearCells

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable)
open Verifier.Sets (rho)
open MldsaGkr.Reduction TerminalDraw Sumcheck
open Row
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 10000

theorem sum_weight {R : Type*} [CommRing R] {n} (r : Fin n → R) :
    ∑ b, weight r b = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i (b : Bool) => if b then r i else 1 - r i)]
  simp

private theorem numeric_weight {k} (r : Fin k → E) (f : Nat → E) :
    (∑ b : Bits k, weight r b * f (address k b)) =
      ∑ j : Fin (2^k), eqAt (List.ofFn r) j * f j := by
  rw [←(address k).sum_comp]
  simp only [weight_eqAt]

private theorem weight_append {a m} (r : Fin (a+m) → E) (x : Bits a) (y : Bits m) :
    weight r (Fin.append x y) = weight (fun i => r (i.castAdd m)) x *
      weight (fun i => r (i.natAdd a)) y := by
  simp only [weight,Fin.prod_univ_add,Fin.append_left,Fin.append_right]

private theorem weight_equiv {a m} (r : Fin (a+m) → E) (x : Bits a) (y : Bits m) :
    weight r ((Fin.appendEquiv a m) (x,y)) = weight (fun i => r (i.castAdd m)) x *
      weight (fun i => r (i.natAdd a)) y := weight_append r x y

set_option maxHeartbeats 550000 in
private theorem free_sum {a m p} (r : Fin ((a+m)+p) → E) (f : Fin (2^p) → Nat → E) :
    (∑ b : Bits ((a+m)+p), f (address p (fun i => b (i.natAdd (a+m))))
      (address a (fun i => b ((i.castAdd m).castAdd p))) * weight r b) =
      compactEval (List.ofFn (fun i : Fin a => r ((i.castAdd m).castAdd p)))
        (List.ofFn (fun i : Fin p => r (i.natAdd (a+m)))) f := by
  rw [←(Fin.appendEquiv (a+m) p).sum_comp,Fintype.sum_prod_type,sum_comm]
  let lo := fun i : Fin (a+m) => r (i.castAdd p)
  let hi := fun i : Fin p => r (i.natAdd (a+m))
  let rr := fun j : Fin a => lo (j.castAdd m)
  let unused := fun j : Fin m => lo (j.natAdd a)
  simp only [Fin.appendEquiv_apply,Fin.append_right,Fin.append_left,weight_equiv]
  change (∑ z : Bits p, ∑ b : Bits (a+m), f (address p z) _ * (weight lo b * weight hi z)) = _
  have one (z : Bits p) :
      (∑ b : Bits (a+m), f (address p z) (address a (fun i => b (i.castAdd m))) *
        (weight lo b * weight hi z)) =
      weight hi z * ∑ j : Fin (2^a), eqAt (List.ofFn rr) j * f (address p z) j := by
    rw [←numeric_weight,←(Fin.appendEquiv a m).sum_comp,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro x _
    simp only [Fin.appendEquiv_apply,Fin.append_left,weight_equiv]
    change (∑ y : Bits m, _ * (weight rr x * weight unused y * weight hi z)) = _
    have perm (y : Bits m) : f (address p z) (address a x) *
        (weight rr x * weight unused y * weight hi z) =
        (weight hi z * (weight rr x * f (address p z) (address a x))) * weight unused y := by ring
    rw [Finset.sum_congr rfl (fun y _ => perm y),←mul_sum,sum_weight,mul_one]
  rw [Finset.sum_congr rfl (fun z _ => one z)]
  unfold compactEval
  rw [←(address p).sum_comp]
  apply sum_congr rfl
  intro z _
  rw [weight_eqAt]
  apply congrArg (_ * ·)
  rw [List.length_ofFn]
  exact Fin.sum_univ_eq_sum_range (fun j : Nat => eqAt (List.ofFn rr) j * f (address p z) j) (2^a)

private theorem free_columns {a h p} (le : a ≤ h) (r : Fin (h+p) → E) (f : Fin (2^p) → Nat → E) :
    let lo := fun i : Fin a => (i.castLE le).castAdd p
    (∑ b : Bits (h+p), f (address p (fun i => b (i.natAdd h))) (address a (b ∘ lo)) * weight r b) =
      compactEval (List.ofFn (r ∘ lo)) (List.ofFn (fun i : Fin p => r (i.natAdd h))) f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  exact free_sum (a := a) (m := m) r f

theorem row_interpolate (v : Variant) {p} (t : ConstraintTable) (r : Fin (dim v p) → E) (f : Fin (2^p) → Nat → E) :
    MvPolynomial.eval r (interpolate id (fun b => f (posIndex v b) (localRow v t b))) =
      compactEval (List.ofFn (fun i => r (low v t i))) (List.ofFn (fun i : Fin p => r (i.natAdd (layout v).rowLog))) f := by
  rw [eval_interpolate]
  exact free_columns (rho_le v t) r f

end
end MldsaGkr.Proof.Protocol.Physical
