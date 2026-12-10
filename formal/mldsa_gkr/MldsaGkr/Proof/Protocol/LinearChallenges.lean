import MldsaGkr.Proof.Protocol.Sumcheck
import MldsaGkr.Proof.Protocol.Joint
import LeanVM.Protocol.EndToEnd.Front.TablePhase

namespace MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier MldsaGkr.Reduction
open MldsaGkr.Bridge.Records (Stack)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
noncomputable section

private theorem sample_append {α : Type} (k m : Nat) (f : List E → VerifierProgram α) :
    (sampleChallenges (k+m)).bind f =
      (do let x ← sampleChallenges k; let y ← sampleChallenges m; f (x++y)) := by
  induction k generalizing f with
  | zero => simp [sampleChallenges, VerifierProgram.ret_bind]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [sampleChallenges, VerifierProgram.pure_eq]
    exact congrArg (sampleChallenge.bind ·) (funext fun a => by
      simpa only [VerifierProgram.bind_eq, VerifierProgram.bind_assoc,
        VerifierProgram.ret_bind,List.cons_append] using ih (fun x => f (a::x)))

private theorem split_location {α : Type} (k p : Nat) (f : List E → List E → E → VerifierProgram α) :
    (drawJoint (k+p)).bind (fun (x,t) => f (x.take k) (x.drop k) t) =
      (do let τ ← sampleChallenges k; let y ← sampleChallenges p
          let t ← sampleChallenge; f τ y t) := by
  simp only [drawJoint,VerifierProgram.bind_assoc]
  rw [sample_append]
  apply sampleN_bind_congr
  intro xs hx
  apply congrArg (fun v => (sampleChallenges p).bind v)
  funext ys
  simp [←hx,sampleChallenge, VerifierProgram.bind_eq, VerifierProgram.bind]

/-- The joint draw in linear consistency followed by its full list of quadratic sumcheck rounds. -/
def linearChallenges (p : Nat) (rhs : List E → List E → E → E) :
    VerifierProgram (List E × List E × E × List E × E) := do
  grindProofOfWork (grindingBits (20+p+685-1))
  let τ ← sampleChallenges 20
  let y ← sampleChallenges p
  let t ← sampleChallenge
  let (r,c) ← sumcheck (rhs τ y t) 3 (List.replicate (22+p) none)
  return (τ,y,t,r,c)

def linearChallengesSpecAll {p : Nat} (hp : p ≤ 53) (carry : Prop)
    (g : Stack (2^p)) (rows : LinearConsistency.Claims (LinearConsistency.SparseRow E p) p)
    (rhs : List E → List E → E → E)
    (rhs_eq : ∀ (xs : List E) (t : E), xs.length = 20+p →
      rhs (xs.take 20) (xs.drop 20) t = LinearConsistency.combined rows (fun i => xs.getD i.val 0) t none) :
    Spec (linearChallenges p rhs)
      (fun _ => carry ∨ ∃ t, LinearConsistency.FalseTerm g (LinearConsistency.targets rows) (LinearConsistency.truths g rows) t)
      (fun (τ,y,t,r,c) _ => τ.length = 20 ∧ y.length = p ∧ r.length = 22+p ∧
        (carry ∨ c ≠ MvPolynomial.eval (fun i => r.getD i.val 0)
          (LinearConsistency.productPoly g (fun j => LinearConsistency.combined rows (fun i => (τ++y).getD i.val 0) t (some j)))))
      εmsg 0 0 := by
  let pre := carry ∨ ∃ t, LinearConsistency.FalseTerm g (LinearConsistency.targets rows) (LinearConsistency.truths g rows) t
  have grind : grindingBits (20+p+685-1) ≠ 0 := positive_work (by lia)
  have cap : discounted (LinearConsistency.drawDim p+LinearConsistency.batchDegree) (grindingBits (20+p+685-1)) ≤ εmsg := by
    change discounted (20+p+684) (grindingBits (20+p+685-1)) ≤ εmsg
    rw [show 20+p+685-1 = 20+p+684 by lia]
    exact grindingBits_discount _
  unfold linearChallenges
  apply (Spec.grindPos (Post := fun _ _ => pre) grind (fun _ h => h) cap).bind'
  intro _
  rw [←split_location]
  apply (linearJointSpecAll (p := p) hp carry g rows).bind'
  rintro ⟨xs,t⟩
  let Ω := fun j => LinearConsistency.combined rows (fun i => xs.getD i.val 0) t (some j)
  let c := rhs (xs.take 20) (xs.drop 20) t
  simp only
  rw [show 22+p = LinearConsistency.roundCount p by unfold LinearConsistency.roundCount LinearConsistency.wordDim; lia]
  apply ((linearRoundsSpec carry g Ω c).frame (fun _ => xs.length = 20+p) (fun _ _ h => h)).mono
    (fun _ h => ⟨h.1,h.2.imp_right (fun ne eq => ne ((rhs_eq xs t h.1).symm.trans eq))⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind'
  rintro ⟨r,v⟩
  apply (Spec.ret _).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
  rintro _ ⟨hl,hr,hw⟩
  refine ⟨by simp [hl],by simp [hl],hr,?_⟩
  simpa only [List.take_append_drop] using hw

end
end MldsaGkr.Proof.Protocol
