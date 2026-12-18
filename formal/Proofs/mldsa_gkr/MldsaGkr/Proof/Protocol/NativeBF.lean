import MldsaGkr.Proof.Protocol.NativePointwise
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open MldsaGkr.Bridge MldsaGkr.Bridge.PhysicalGadgets MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

local macro "rawForm" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.formAt))

def nativeMembers (f : Nat) : List Nat := if f=0 then [0,1,2,3,8,9,10,11] else if f=1 then [4,5,6,7] else [12]
def bfB (c : GadgetClaim) (one : E) (bit : Nat → E) (pi t j side b : Nat) :=
  let r := butterflyAddr t j side
  claimW c (1+23*side+b)*formEvalAt one bit (oldBits pi t r b) +
    claimW c (1+23*(side+2)+b)*bit (outputBase pi t b+r)
def bfSide (c : GadgetClaim) (one : E) (bit : Nat → E) (pi t j side : Nat) :=
  (∑ b ∈ range 23, bfB c one bit pi t j side b) +
    if side=0 then ∑ b ∈ range 26, claimW c (93+b)*bit (auxBase pi t b+j) else 0

private theorem native_port (bit : Nat → E) (one : E) (t r name b) :
    rawForm bit one t r (portForm t name b) = formEvalAt one bit (portBits t r name b) := by
  change _ + sumE _ = _ + _
  simp only [LeanVM.Protocol.EndToEnd.Front.sumE_eq_sum,portBits,List.map_map,Function.comp_def]
  rfl

private theorem native_previous_stage_input (bit : Nat → E) (one : E) (h pi r b : Nat) :
    (if h>0 then bit (outputBase pi (h-1) b+r)
    else if 8 ≤ pi && pi < 12 then
      if b<13 then 0 else bit (Records.Field.pk.base+256+10*((pi-8)*256+r)+b-13)
    else if pi<4 then rawForm bit one .zd (256*pi+r) (portForm .zd "zc" b)
    else if pi<8 then rawForm bit one .rd (256*(pi-4)+r) (portForm .rd "r" b)
    else if b==0 || b≥13 then rawForm bit one .sb (256*39+r) (portForm .sb "cur" (if b≥13 then 1 else 0)) else 0) =
      formEvalAt one bit (oldBits pi h r b) := by
  simp only [oldBits,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,native_port]
  split_ifs <;> simp [formEvalAt,tap]

theorem bf_native (rhs : Bool) (bit : Nat → E) (p f : Nat) (hf : f≠3) (y : List E)
    (th : Array E) (c : GadgetClaim) (targets : List E) :
    let pt := c.point.drop (p-4)
    let ord := (eqKernel (pt.take 7)).toArray
    let members := (nativeMembers f).zip (eqKernel (pt.drop 10))
    let one := if rhs then sumE c.mu else 0
    let atBit := fun a => (if rhs then 0 else eqEval (c.point.take (p-4)) (y.drop 4) * dot (eqKernel (y.take 4)) c.mu) * bit a
    rawBoundary rhs bit p f y th c targets = (if rhs then publicTargets th (660+8*f) c targets else 0) +
      ∑ t ∈ range 8, (members.map fun (pi,m) => ∑ side ∈ range 2, ∑ j ∈ range 128,
        m * th.getD (660+8*f+t) 0 * ord.getD j 0 * bfSide c one atBit pi t j side).sum := by
  intro pt ord members one atBit
  let term := fun (t : Nat) (v : Nat × E) (side j : Nat) =>
    v.2 * th.getD (660+8*f+t) 0 * ord.getD j 0 * bfSide c one atBit v.1 t j side
  let per := fun t (v : Nat × E) => ∑ side ∈ range 2, ∑ j ∈ range 128, term t v side j
  unfoldBoundary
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
          rw [range_steps _ _ (bfB c one atBit pi t j side) 0]
          · simp only [Bind.bind,Pure.pure,zero_add]
            by_cases z : side=0
            · simp only [z,beq_self_eq_true,ite_true]
              rw [range_steps _ _ (fun b => claimW c (93+b)*atBit (auxBase pi t b+j)) _]
              · simp only [term,bfSide,ite_true]
                rfl
              · intro b _ v
                rfl
            · simp only [beq_iff_eq,z,ite_false]
              simp only [term,bfSide,z,ite_false,add_zero]
              rfl
          · intro b _ v
            change ForInStep.yield (v + _ + _) = ForInStep.yield (v+bfB c one atBit pi t j side b)
            rw [add_assoc]
            unfold bfB
            dsimp only
            rw [←native_previous_stage_input atBit one t pi (butterflyAddr t j side) b]
            rfl

end
end MldsaGkr.Proof.Protocol

