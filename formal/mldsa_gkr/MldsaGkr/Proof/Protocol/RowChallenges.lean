import MldsaGkr.Proof.Protocol.RowTarget
import MldsaGkr.Proof.Protocol.Sumcheck

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction
open MldsaGkr.Bridge.Records (Stack)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal
noncomputable section

/-- The challenge part of the actual row constraints, ending before the column messages. -/
def rowChallenges (p : Nat) (cs : List PointClaim) :
    VerifierProgram (List E × E × List E × E) := do
  grindProofOfWork (grindingBits (14+p+451+5))
  let τ ← sampleChallenges (14+p)
  let α ← sampleChallenge
  let (r,c) ← sumcheck (dot ((powers α 457).drop 451) (cs.map Prod.snd)) 5 (List.replicate (14+p) none)
  return (τ,α,r,c)

def rowChallengesSpecAll {p : Nat} (hp : p ≤ 53) (g : Stack (2^p)) (β : E)
    (cs : List PointClaim) (hcs : cs.length = 6) (carry : Prop) :
    let pr := rowPrior (p := p) β cs
    Spec (rowChallenges p cs)
      (fun _ => carry ∨ (∃ i t, ¬ MldsaGkr.Bridge.ConstraintWiring.CubeRows g i t) ∨
        ∃ j, RowConstraints.discrepancy pr g (RowConstraints.item j) ≠ 0 ∧
          (RowConstraints.discrepancy pr g (RowConstraints.item j)).totalDegree ≤ RowConstraints.dim p)
      (fun (τ,α,r,c) _ => τ.length = 14+p ∧ r.length = 14+p ∧
        (carry ∨ c ≠ MvPolynomial.eval (fun i => r.getD i.val 0)
          (RowConstraints.row_table_poly pr g (fun i => τ.getD i.val 0) α))) εmsg 0 0 := by
  let pr := rowPrior (p := p) β cs
  let pre := carry ∨ (∃ i t, ¬ MldsaGkr.Bridge.ConstraintWiring.CubeRows g i t) ∨
    ∃ j, RowConstraints.discrepancy pr g (RowConstraints.item j) ≠ 0 ∧
      (RowConstraints.discrepancy pr g (RowConstraints.item j)).totalDegree ≤ RowConstraints.dim p
  have grind : grindingBits (14+p+451+5) ≠ 0 := positive_work (by lia)
  have cap : discounted (RowConstraints.dim p+RowConstraints.batchDegree) (grindingBits (14+p+451+5)) ≤ εmsg := by
    rw [RowConstraints.batch_degree_value]
    exact grindingBits_discount _
  unfold rowChallenges
  apply (Spec.grindPos (Post := fun _ _ => pre) grind (fun _ h => h) cap).bind'
  intro _
  let rest := fun (z : List E × E) => do
    let (r,c) ← sumcheck (dot ((powers z.2 457).drop 451) (cs.map Prod.snd)) 5 (List.replicate (14+p) none)
    return (z.1,z.2,r,c)
  have split : ((drawJoint (14+p)).bind rest) = (do
      let τ ← sampleChallenges (14+p)
      let α ← sampleChallenge
      rest (τ,α)) := by simp [drawJoint, sampleChallenge, VerifierProgram.bind_assoc,
        VerifierProgram.bind_eq, VerifierProgram.bind]
  rw [←split]
  apply (rowJointSpecAll (p := p) hp carry pr g).bind'
  rintro ⟨τ,α⟩
  let start := dot ((powers α 457).drop 451) (cs.map Prod.snd)
  apply ((rowRoundsSpec carry pr g (fun i => τ.getD i.val 0) α start).frame
    (fun _ => τ.length = 14+p) (fun _ _ h => h)).mono
    (fun _ h => ⟨h.1,h.2.imp_right fun ne eq => ne (eq.symm.trans (row_target β α cs hcs).symm)⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind'
  rintro ⟨r,c⟩
  apply (Spec.ret (τ,α,r,c)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

end
end MldsaGkr.Proof.Protocol
