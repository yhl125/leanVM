import MldsaGkr.Proof.Protocol.SlotValues
namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction GadgetLayer FixedProjection TerminalDraw LinearConsistency
open MldsaGkr.Bridge MldsaGkr.Bridge.PhysicalGadgets MldsaGkr.Bridge.ConstraintWiring
open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

scoped macro "rawBoundary" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.boundaryTerm))
scoped macro "unfoldBoundary" : tactic => do
  let id := Lean.mkIdent (Lean.mkPrivateNameCore
    `MldsaGkr.Verifier.Linear `MldsaGkr.Verifier.boundaryTerm)
  `(tactic| unfold $id:ident)

def publicTargets (theta : Array E) (first : Nat) (c : GadgetClaim) (targets : List E) :=
  sumE (targets.zipIdx.map fun (t,i) => theta.getD (first+i) 0 * (t+claimW c 0*sumE c.mu))

def pwK (c : GadgetClaim) (bit : Nat → E) (l j b k : Nat) :=
  claimW c (1+23*k+b)*bit (columnOffset .ah (256*(4*l+k)+j) b) +
    claimW c (1+23*(4+k)+b)*bit (outputBase k 7 b+j)
def pwExtra (c : GadgetClaim) (bit : Nat → E) (j b : Nat) (pair : Nat × Nat) :=
  claimW c (1+23*pair.1+b)*bit (outputBase pair.2 7 b+j)
def pwQuot (c : GadgetClaim) (bit : Nat → E) (l j b : Nat) :=
  claimW c (254+b)*bit (quotientBase b+256*l+j)
def pwWord (c : GadgetClaim) (bit : Nat → E) (l j b : Nat) :=
  (∑ k ∈ range 4, pwK c bit l j b k) + ([(8,12),(9,8+l),(10,4+l)].map (pwExtra c bit j b)).sum

theorem pw_native (rhs : Bool) (bit : Nat → E) (p : Nat) (y : List E)
    (th : Array E) (c : GadgetClaim) (targets : List E) :
    let pt := c.point.drop (p-4)
    let freq := (eqKernel (pt.take 8)).toArray
    let row := (eqKernel (pt.drop 8)).toArray
    let atBit := fun a => (eqEval (c.point.take (p-4)) (y.drop 4) * dot (eqKernel (y.take 4)) c.mu) * bit a
    rawBoundary rhs bit p 3 y th c targets =
      if rhs then publicTargets th 684 c targets else
      ∑ l ∈ range row.size, ∑ j ∈ range freq.size, th.getD 684 0 * row.getD l 0 * freq.getD j 0 * pwAt c atBit l j := by
  intro pt freq row atBit
  cases rhs
  case true => rfl
  case false =>
    unfoldBoundary
    let term := fun l j => th.getD 684 0 * row.getD l 0 * freq.getD j 0 * pwAt c atBit l j
    change forIn (m:=Id) [:row.size] (0:E) _ = ∑ l ∈ range row.size, ∑ j ∈ range freq.size, term l j
    rw [range_steps _ _ (fun l => ∑ j ∈ range freq.size, term l j) 0]
    · simp
    · intro l _ init
      simp only [Bind.bind,Pure.pure]
      rw [range_steps _ _ (term l) init]
      · rfl
      · intro j _ acc
        rw [range_steps _ _ (pwWord c atBit l j) 0]
        · rw [range_steps _ _ (pwQuot c atBit l j) _]
          · simp only [zero_add]
            rfl
          · intro b _ v
            rfl
        · intro b _ v
          rw [range_steps _ _ (pwK c atBit l j b) v]
          · rw [list_steps _ _ (pwExtra c atBit j b) _]
            · unfold pwWord
              simp only [add_assoc]
            · rintro ⟨k,pi⟩ _ s
              rfl
          · intro k _ s
            change ForInStep.yield (s + _ + _) = ForInStep.yield (s + pwK c atBit l j b k)
            rw [add_assoc]
            rfl

end
end MldsaGkr.Proof.Protocol

