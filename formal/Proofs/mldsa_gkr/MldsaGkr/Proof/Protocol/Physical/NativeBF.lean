import MldsaGkr.Proof.Protocol.NativeBF
import MldsaGkr.Proof.Protocol.Physical.NativePointwise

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

def bfB (c : GadgetClaim) (one : E) (bit : Nat → E) (pi t j side b : Nat) :=
  let r := butterflyAddr t j side
  claimW c (1+23*side+b)*oldBits V bit one pi t r b +
    claimW c (1+23*(side+2)+b)*bit (outputBase V pi t b+r)
def bfSide (c : GadgetClaim) (one : E) (bit : Nat → E) (pi t j side : Nat) :=
  (∑ b ∈ range 23, bfB V c one bit pi t j side b) +
    if side=0 then ∑ b ∈ range 26, claimW c (93+b)*bit (auxBase V pi t b+j) else 0

theorem bf_native (rhs : Bool) (bit : Nat → E) (p f : Nat) (hf : f≠3) (y : List E)
    (th : Array E) (c : GadgetClaim) (targets : List E) :
    let pt := c.point.drop (p-4)
    let ord := (eqKernel (pt.take 7)).toArray
    let members := ((Verifier.Sets.Data.members V).getD f []).zip (eqKernel (pt.drop 10))
    let one := if rhs then sumE c.mu else 0
    let atBit := fun a => (if rhs then 0 else eqEval (c.point.take (p-4)) (y.drop 4) * dot (eqKernel (y.take 4)) c.mu) * bit a
    Verifier.Sets.boundaryTerm V rhs bit p f y th c targets = (if rhs then publicTargets th (boundaryStart V f) c targets else 0) +
      ∑ t ∈ range 8, (members.map fun (pi,m) => ∑ side ∈ range 2, ∑ j ∈ range 128,
        m * th.getD (boundaryStart V f+t) 0 * ord.getD j 0 * bfSide V c one atBit pi t j side).sum := by
  intro pt ord members one atBit
  let term := fun (t : Nat) (v : Nat × E) (side j : Nat) =>
    v.2 * th.getD (boundaryStart V f+t) 0 * ord.getD j 0 * bfSide V c one atBit v.1 t j side
  let per := fun t (v : Nat × E) => ∑ side ∈ range 2, ∑ j ∈ range 128, term t v side j
  delta Verifier.Sets.boundaryTerm
  simp only [hf,ite_false]
  change forIn (m:=Id) [:8] _ _ = _ + ∑ t ∈ range 8, (members.map (per t)).sum
  rw [range_steps _ _ (fun t => (members.map (per t)).sum) _]
  · rfl
  · intro t _ init
    rw [list_steps _ _ (per t) init]
    · rfl
    · rintro ⟨pi,m⟩ _ acc
      dsimp only
      rw [range_steps _ _ (fun side => ∑ j ∈ range 128, term t (pi,m) side j) acc]
      · rfl
      · intro side _ acc
        rw [range_steps _ _ (term t (pi,m) side) acc]
        · rfl
        · intro j _ acc
          rw [range_steps _ _ (bfB V c one atBit pi t j side) 0]
          · simp only [Bind.bind,Pure.pure,zero_add]
            by_cases z : side=0
            · simp only [z,beq_self_eq_true,ite_true]
              rw [range_steps _ _ (fun b => claimW c (93+b)*atBit (auxBase V pi t b+j)) _]
              · simp only [term,bfSide,ite_true]
                rfl
              · intro b _ v
                rfl
            · simp only [beq_iff_eq,z,ite_false]
              simp only [term,bfSide,z,ite_false,add_zero]
              rfl
          · intro b _ v
            change ForInStep.yield (v + _ + _) = ForInStep.yield (v+bfB V c one atBit pi t j side b)
            rw [add_assoc]
            unfold bfB
            dsimp only
            unfold oldBits
            rw [LocalWiring.form_eq]
            rfl

end Family
end
end MldsaGkr.Proof.Protocol.Physical
