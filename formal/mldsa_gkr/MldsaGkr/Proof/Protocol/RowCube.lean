import MldsaGkr.Proof.Protocol.RowTarget
import MldsaGkr.Proof.Protocol.Slices
import MldsaGkr.Reduction.GadgetLayer.Cube
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Reduction RowConstraints TerminalDraw Sumcheck
open LeanVM.Parameters Finset
noncomputable section
set_option maxRecDepth 10000

private theorem addr_cons {k} (x : Bool) (b : Bits k) :
    (address _ (Fin.cons x b)).val = 2*(address k b).val + (if x then 1 else 0) := by
  simp only [address_val,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Fin.val_zero,pow_zero,
    Fin.val_succ,pow_succ',Finset.mul_sum,mul_ite,mul_zero,Nat.add_comm]

theorem mle_cube {k : Nat} (r : Fin k → E) (f : Nat → E) :
    ProductTreeStep.mle (List.ofFn r) f = ∑ b : Bits k, weight r b * f (address _ b) := by
  induction k generalizing f with
  | zero => simp [Bits,weight]
  | succ k ih =>
    let w := fun (i : Fin (k+1)) (b : Bool) => if b then r i else 1-r i
    change _ = GadgetLayer.weighted w _
    rw [List.ofFn_succ,ProductTreeStep.mle_cons,GadgetLayer.weighted_cons]
    simp only [ProductTreeStep.blend,ProductTreeStep.lo,ProductTreeStep.hi,ih,
      GadgetLayer.weighted,Fin.tail_def,w,weight,addr_cons,Bool.false_eq_true,ite_false,ite_true,
      Nat.add_zero]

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
  let compact := Fin.append (rowPart r) (posPart r)
  have e : List.ofFn compact = List.ofFn (rowPart r) ++ List.ofFn (posPart r) := by
    rw [List.ofFn_add]
    simp [compact,Fin.append_right]
  rw [←e,mle_cube,triple_sum (a := a) (m := m) (p := p)]
  conv_rhs => rw [←(Fin.appendEquiv a p).sum_comp,Fintype.sum_prod_type,sum_comm]
  simp only [padded_weight]
  simp only [triple,Fin.append_left,Fin.append_right,
    Fin.appendEquiv_apply,weight,Fin.prod_univ_add,compact,
    mul_ite,ite_mul,mul_one,zero_mul,mul_zero,
    sum_ite_eq',mem_univ,ite_true]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro x _
  have addr : (address (a+p) (Fin.append x z)).val =
      (address a x).val + 2^a*(address p z).val := by
    simp only [address_val,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
      Fin.val_castAdd,Fin.val_natAdd,pow_add,mul_sum,mul_ite,mul_zero]
  exact congrArg (fun j => _ * f j) addr.symm

-- Share the same checked split into live and padding bits for all three row identities.
macro "row_widths " t:ident " with " a:ident m:ident h:ident " => " k:tacticSeq : tactic =>
  `(tactic|
    (cases $t:ident with
    | rd =>
      let $a := 10
      let $m := 4
      have $h : rho .rd = $a := by decide
      ($k:tacticSeq)
    | zd =>
      let $a := 10
      let $m := 4
      have $h : rho .zd = $a := by decide
      ($k:tacticSeq)
    | xa =>
      let $a := 13
      let $m := 1
      have $h : rho .xa = $a := by decide
      ($k:tacticSeq)
    | sc =>
      let $a := 9
      let $m := 5
      have $h : rho .sc = $a := by decide
      ($k:tacticSeq)
    | sj =>
      let $a := 6
      let $m := 8
      have $h : rho .sj = $a := by decide
      ($k:tacticSeq)
    | sb =>
      let $a := 14
      let $m := 0
      have $h : rho .sb = $a := by decide
      ($k:tacticSeq)
    | hd =>
      let $a := 7
      let $m := 7
      have $h : rho .hd = $a := by decide
      ($k:tacticSeq)
    | he =>
      let $a := 0
      let $m := 14
      have $h : rho .he = $a := by decide
      ($k:tacticSeq)
    | ah =>
      let $a := 12
      let $m := 2
      have $h : rho .ah = $a := by decide
      ($k:tacticSeq)))

set_option maxHeartbeats 2000000 in
/-- The padded high row bits select exactly one copy of each physical PRODUCT leaf. -/
theorem row_mle {p : Nat} (t : MldsaGkr.Bridge.ConstraintWiring.Table) (r : Fin (dim p) → E) (f : Nat → E) :
    (∑ b : Bits (dim p), selector t r (vertex b) *
      f (localRow t b + 2^(rho t)*(posIndex b).val)) =
    ProductTreeStep.mle (List.ofFn (fun i => r (low t i)) ++ List.ofFn (fun i : Fin p => r (i.natAdd 14))) f := by
  row_widths t with a m width =>
    simp only [selector,active,localRow,low,posIndex,width]
    exact padded_sum (a := a) (m := m) (p := p) r f

end
end MldsaGkr.Proof.Protocol

