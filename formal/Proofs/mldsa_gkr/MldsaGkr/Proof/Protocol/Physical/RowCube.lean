import MldsaGkr.Proof.Protocol.Physical.RowGeometry
import MldsaGkr.Reduction.Sets.Sums

namespace MldsaGkr.Proof.Protocol.Physical
open Profiles (Variant layout)
open MldsaGkr.Verifier (ConstraintTable)
open Verifier.Sets (rho)
open MldsaGkr.Reduction TerminalDraw Sumcheck
open Row
open LeanVM.Parameters LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 10000

namespace Cube

private def triple {a m p : Nat} (x : Bits a) (y : Bits m) (z : Bits p) : Bits ((a+m)+p) :=
  Fin.append (Fin.append x y) z

private theorem triple_sum {a m p : Nat} (f : Bits ((a+m)+p) → E) :
    ∑ b, f b = ∑ z : Bits p, ∑ x : Bits a, ∑ y : Bits m, f (triple x y z) := by
  rw [←(Fin.appendEquiv (a+m) p).sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←(Fin.appendEquiv a m).sum_comp,Fintype.sum_prod_type]
  rfl

private def padded {a m p} (r : Fin ((a+m)+p) → E) (b : Bits ((a+m)+p)) :=
  ∏ i, if i.val < a ∨ a+m ≤ i.val then 1 + r i + vertex b i else vertex b i

private def rowPart {a m p} (x : Fin ((a+m)+p) → E) (i : Fin a) := x ((i.castAdd m).castAdd p)
private def posPart {a m p} (x : Fin ((a+m)+p) → E) (i : Fin p) := x (i.natAdd (a+m))

private theorem padded_weight {a m p} (r : Fin ((a+m)+p) → E) (x : Bits a) (y : Bits m) (z : Bits p) :
    padded r (triple x y z) = weight (rowPart r) x * (if y = fun _ => true then 1 else 0) *
      weight (posPart r) z := by
  have factor (u : E) (b : Bool) : 1+u+(if b then 1 else 0) = if b then u else 1-u := by
    cases b <;> simp [sub_eq_add_neg,CharTwo.neg_eq,add_comm,add_left_comm,CharTwo.add_self_eq_zero]
  rw [padded,Fin.prod_univ_add,Fin.prod_univ_add]
  simp only [Fin.val_castAdd,Fin.val_natAdd]
  simp (disch := lia) only [triple,vertex,Fin.append_left,Fin.append_right,
    ite_true,or_true,true_or,Fin.is_lt,Nat.not_lt_of_ge,
    Nat.le_add_right,Nat.add_le_add_iff_left,factor]
  change (_ * ∏ j : Fin m, _) * _ = _
  congr 2
  simp [Nat.not_le_of_gt (Fin.is_lt _), Fintype.prod_boole,←funext_iff]

private theorem padded_sum {a m p : Nat} (r : Fin ((a+m)+p) → E) (f : Nat → E) :
    (∑ b : Bits ((a+m)+p), padded r b * f ((address a (fun i => b ((i.castAdd m).castAdd p))).val +
      2^a * (address p (fun i => b (i.natAdd (a+m)))).val)) =
    ProductTreeStep.mle (List.ofFn (rowPart r) ++ List.ofFn (posPart r)) f := by
  rw [Reduction.Sets.split_sum,triple_sum (a := a) (m := m) (p := p)]
  simp only [padded_weight]
  simp only [triple, Fin.append_left, Fin.append_right, mul_ite, ite_mul,
    mul_one, zero_mul, mul_zero, sum_ite_eq', mem_univ, ite_true, mul_sum]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  ring

theorem selected {a h p : Nat} (le : a ≤ h) (r : Fin (h+p) → E) (f : Nat → E) :
    let lo := fun i : Fin a => (i.castLE le).castAdd p
    (∑ b : Bits (h+p), (∏ i, if i.val < a ∨ h ≤ i.val then 1 + r i + vertex b i else vertex b i) *
      f ((address a (b ∘ lo)).val + 2^a * (address p (fun i => b (i.natAdd h))).val)) =
    ProductTreeStep.mle (List.ofFn (r ∘ lo) ++ List.ofFn (fun i : Fin p => r (i.natAdd h))) f := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  exact padded_sum (a := a) (m := m) r f

end Cube

set_option maxHeartbeats 300000 in
theorem row_mle (v : Variant) {p : Nat} (t : ConstraintTable) (r : Fin (dim v p) → E) (f : Nat → E) :
    (∑ b : Bits (dim v p), selector v t r (vertex b) *
      f (localRow v t b + 2^(rho v t)*(posIndex v b).val)) =
    ProductTreeStep.mle (List.ofFn (fun i => r (low v t i)) ++
      List.ofFn (fun i : Fin p => r (i.natAdd (layout v).rowLog))) f := by
  have e := Cube.selected (rho_le v t) r f
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro b _
  apply congrArg₂ (· * ·)
  · apply prod_congr rfl
    intro i _
    by_cases h : active v t i
    · rw [ite_eq_left h,ite_eq_left (show i.val < rho v t ∨ (layout v).rowLog ≤ i.val from h)]
    · rw [ite_eq_right h,ite_eq_right (show ¬(i.val < rho v t ∨ (layout v).rowLog ≤ i.val) from h)]
  · rfl

end
end MldsaGkr.Proof.Protocol.Physical
