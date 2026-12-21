import MldsaGkr.Proof.Protocol.RowChallenges
import MldsaGkr.Proof.Protocol.Physical.Joint
import MldsaGkr.Proof.Protocol.Physical.Sumcheck
import MldsaGkr.Proof.Protocol.Physical.RowTarget

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant params_variant)
open Profiles (Variant layout)
open MldsaGkr.Bridge.Sets (Stack position)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound
open scoped ENNReal
noncomputable section

/-- The challenge part of the actual row constraints, ending before the column messages. -/
def rowChallenges (v : Variant) (p : Nat) (cs : List PointClaim) :
    VerifierProgram (List E × E × List E × E) := do
  let τ ← sampleChallenges (Row.dim v p)
  let α ← sampleChallenge
  let (r,c) ← sumcheck (dot ((powers α ((layout v).equations+6)).drop (layout v).equations) (cs.map Prod.snd)) 5 (List.replicate (Row.dim v p) none)
  return (τ,α,r,c)

def rowChallengesSpecAll (p : Params) (hp : Wide p) {d : Nat} (hd : d ≤ 23) (g : Stack (2^d)) (β : E)
    (cs : List PointClaim) (hcs : cs.length = 6) (carry : Prop) :
    let pr := rowPrior (variant p hp) (p := d) β cs
    Spec (rowChallenges (variant p hp) d cs)
      (fun _ => carry ∨ (∃ i, ¬ Reduction.Sets.Cubes p (position g i)) ∨
        ∃ j, Row.discrepancy (variant p hp) pr g (Row.item (variant p hp) j) ≠ 0 ∧
          (Row.discrepancy (variant p hp) pr g (Row.item (variant p hp) j)).totalDegree ≤ Row.dim (variant p hp) d)
      (fun (τ,α,r,c) _ => τ.length = Row.dim (variant p hp) d ∧ r.length = Row.dim (variant p hp) d ∧
        (carry ∨ c ≠ MvPolynomial.eval (fun i => r.getD i.val 0)
          (Row.row_table_poly (variant p hp) pr g (fun i => τ.getD i.val 0) α))) εmsg (rowLead p hp d) 0 := by
  let pr := rowPrior (variant p hp) (p := d) β cs
  unfold rowChallenges
  let rest := fun (z : List E × E) => do
    let (r,c) ← sumcheck (dot ((powers z.2 ((layout (variant p hp)).equations+6)).drop (layout (variant p hp)).equations) (cs.map Prod.snd)) 5 (List.replicate (Row.dim (variant p hp) d) none)
    return (z.1,z.2,r,c)
  have split : ((drawJoint (Row.dim (variant p hp) d)).bind rest) = (do
      let τ ← sampleChallenges (Row.dim (variant p hp) d)
      let α ← sampleChallenge
      rest (τ,α)) := by simp [drawJoint, sampleChallenge, VerifierProgram.bind_assoc,
        VerifierProgram.bind_eq, VerifierProgram.bind]
  rw [←split]
  apply (rowJointSpecAll p hp hd carry pr g).bind'
  rintro ⟨τ,α⟩
  let start := dot ((powers α ((layout (variant p hp)).equations+6)).drop (layout (variant p hp)).equations) (cs.map Prod.snd)
  apply ((rowRoundsSpec (variant p hp) carry pr g (fun i => τ.getD i.val 0) α start).frame
    (fun _ => τ.length = Row.dim (variant p hp) d) (fun _ _ h => h)).mono
    (fun _ h => ⟨h.1,h.2.imp_right fun ne eq => ne (eq.symm.trans (row_target (variant p hp) β α cs hcs).symm)⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind'
  rintro ⟨r,c⟩
  apply (Spec.ret (τ,α,r,c)).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
  exact fun _ h => ⟨h.1,h.2.1,h.2.2⟩

end
end MldsaGkr.Proof.Protocol.Physical
