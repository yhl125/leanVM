import MldsaGkr.Proof.Protocol.NativePointwise
import MldsaGkr.Proof.Protocol.Physical.SlotValues

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
open Profiles (Variant)
open Verifier.Sets (params retained outputBase quotientBase auxBase Kind boundaryStart)
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
namespace Family
variable (V : Variant)

def pwK (c : GadgetClaim) (bit : Nat → E) (r j b k : Nat) :=
  claimW c (1+23*k+b)*bit (retained V .ah (256*(r*(params V).l+k)+j) b)

def pwExtra (c : GadgetClaim) (bit : Nat → E) (j b : Nat) (pair : Nat × Nat) :=
  claimW c (1+23*((params V).l+pair.2)+b)*bit (outputBase V pair.1 7 b+j)

def pwQuot (c : GadgetClaim) (bit : Nat → E) (r j b : Nat) :=
  claimW c (70+46*(params V).l+b)*bit (quotientBase V b+256*r+j)

private theorem extra_sum (c : GadgetClaim) (bit : Nat → E) (r j b : Nat) (z : E) :
    let a := params V
    z + (∑ k ∈ range a.l, pwK V c bit r j b k) +
        (((List.range a.l ++ [a.l+2*a.k,a.l+a.k+r,a.l+r]).zipIdx).map (pwExtra V c bit j b)).sum =
      z + pwWord V c bit r j b := by
  intro a
  have eq : (List.range a.l).zipIdx = (List.range a.l).map (fun i => (i,i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  rw [List.zipIdx_append,eq,List.map_append,List.sum_append,List.length_range,Nat.zero_add,
    List.map_map,range_values]
  simp only [List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    add_zero,pwWord,pwExtra,pwK,Function.comp_apply,a,←Nat.two_mul,
    show (params V).l+((params V).l+1)=2*(params V).l+1 by omega,
    show (params V).l+((params V).l+1+1)=2*(params V).l+2 by omega,add_assoc]

theorem pw_native (rhs : Bool) (bit : Nat → E) (p : Nat) (y : List E)
    (th : Array E) (c : GadgetClaim) (targets : List E) :
    let pt := c.point.drop (p-4)
    let freq := (eqKernel (pt.take 8)).toArray
    let row := (eqKernel (pt.drop 8)).toArray
    let atBit := fun a => (eqEval (c.point.take (p-4)) (y.drop 4) * dot (eqKernel (y.take 4)) c.mu) * bit a
    Verifier.Sets.boundaryTerm V rhs bit p 3 y th c targets =
      if rhs then publicTargets th (boundaryStart V 3) c targets else
      ∑ l ∈ range row.size, ∑ j ∈ range freq.size, th.getD (boundaryStart V 3) 0 * row.getD l 0 * freq.getD j 0 * pwAt V c atBit l j := by
  intro pt freq row atBit
  cases rhs
  case true => rfl
  case false =>
    delta Verifier.Sets.boundaryTerm
    let term := fun l j => th.getD (boundaryStart V 3) 0 * row.getD l 0 * freq.getD j 0 * pwAt V c atBit l j
    change forIn (m:=Id) [:row.size] (0:E) _ = ∑ l ∈ range row.size, ∑ j ∈ range freq.size, term l j
    rw [range_steps _ _ (fun l => ∑ j ∈ range freq.size, term l j) 0]
    · simp
    · intro l _ init
      simp only [Bind.bind,Pure.pure]
      rw [range_steps _ _ (term l) init]
      · rfl
      · intro j _ acc
        rw [show 1+23*(2*(params V).l+3) = 70+46*(params V).l by omega]
        by_cases h : l < (params V).k
        · simp only [h,ite_true]
          rw [range_steps _ _ (pwWord V c atBit l j) 0]
          · rw [range_steps _ _ (pwQuot V c atBit l j) _]
            · simp only [zero_add,term,pwAt,h,ite_true]
              rfl
            · intro b _ v
              rfl
          · intro b _ v
            rw [range_steps _ _ (pwK V c atBit l j b) v]
            · rw [list_steps _ _ (pwExtra V c atBit j b) _]
              · rw [extra_sum]
              · rintro ⟨pi,k⟩ _ s
                rfl
            · intro k _ s
              rfl
        · simp only [h,ite_false]
          rw [range_steps _ _ (pwQuot V c atBit l j) _]
          · simp only [term,pwAt,h,ite_false]
            rfl
          · intro b _ v
            rfl

end Family
end
end MldsaGkr.Proof.Protocol.Physical
