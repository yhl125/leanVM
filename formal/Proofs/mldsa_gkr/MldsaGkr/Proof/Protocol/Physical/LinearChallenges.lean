import MldsaGkr.Proof.Protocol.LinearChallenges
import MldsaGkr.Proof.Protocol.Physical.LinearMatrix
import MldsaGkr.Proof.Protocol.Physical.Sumcheck
import MldsaGkr.Proof.Protocol.Physical.Joint
import MldsaGkr.Proof.Protocol.Physical.FrontGkr

namespace MldsaGkr.Proof.Protocol.Physical
open MldsaGkr.Verifier MldsaGkr.Reduction
open MldsaGkr.Bridge.Sets (Stack)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier VerifierProgram
open LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.EndToEnd.Front
noncomputable section

open Profiles (Variant layout)
open Linear
open Finset
variable (V : Variant)

private def point {k : Nat} (xs : List E) (i : Fin k) := xs.getD i.val 0

private theorem point_ofFn {k : Nat} (f : Fin k → E) :
    point (List.ofFn f) = f := by
  funext i
  simp [point, List.getD_eq_getElem?_getD, i.isLt]

def linearJointSpecAll {p : Nat} (hp : p ≤ 23) (carry : Prop) (g : Stack (2^p))
    (rows : Linear.Claims V p) :
    Spec (drawJoint (LinearConsistency.drawDim p))
      (fun _ => carry ∨ ∃ t, Linear.FalseTerm g rows t)
      (fun (xs,a) _ => xs.length = LinearConsistency.drawDim p ∧
        (carry ∨ (Linear.combined rows (point xs) a) none ≠
          ∑ b, MvPolynomial.eval (Sumcheck.vertex b)
            (Linear.productPoly g (fun j => Linear.combined rows (point xs) a (some j)))))
      εmsg (rawError (LinearConsistency.drawDim p + Linear.batchDegree V)) 0 := by
  apply jointSpec
  · apply LeanVM.Protocol.EndToEnd.Sound.div_card_lt_one
    have : Linear.batchDegree V ≤ 776 := by cases V <;> decide
    change 20+p+Linear.batchDegree V ≤ _
    lia
  rintro (hc | hw)
  · simp [hc]
  · apply (card_le_card _).trans (Linear.linearConsistency_joint_bad_le g rows hw)
    rintro ⟨xs,a⟩ hm
    simp [point_ofFn] at hm ⊢
    exact hm.2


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
  let τ ← sampleChallenges 20
  let y ← sampleChallenges p
  let t ← sampleChallenge
  let (r,c) ← sumcheck (rhs τ y t) 3 (List.replicate (23+p) none)
  return (τ,y,t,r,c)

def linearChallengesSpecAll {p : Nat} (hp : p ≤ 23) (carry : Prop)
    (g : Stack (2^p)) (rows : Linear.Claims V p)
    (rhs : List E → List E → E → E)
    (rhs_eq : ∀ (xs : List E) (t : E), xs.length = 20+p →
      rhs (xs.take 20) (xs.drop 20) t = Linear.combined rows (fun i => xs.getD i.val 0) t none) :
    Spec (linearChallenges p rhs)
      (fun _ => carry ∨ ∃ t, Linear.FalseTerm g rows t)
      (fun (τ,y,t,r,c) _ => τ.length = 20 ∧ y.length = p ∧ r.length = 23+p ∧
        (carry ∨ c ≠ MvPolynomial.eval (fun i => r.getD i.val 0)
          (Linear.productPoly g (fun j => Linear.combined rows (fun i => (τ++y).getD i.val 0) t (some j)))))
      εmsg (linearLead V p) 0 := by
  rw [linearLead,←Linear.degree_eq]
  unfold linearChallenges
  rw [←split_location]
  apply (linearJointSpecAll V (p := p) hp carry g rows).bind'
  rintro ⟨xs,t⟩
  let Ω := fun j => Linear.combined rows (fun i => xs.getD i.val 0) t (some j)
  let c := rhs (xs.take 20) (xs.drop 20) t
  simp only
  rw [show 23+p = Linear.roundCount p by unfold Linear.roundCount Linear.wordDim; lia]
  apply ((linearRoundsSpec carry g Ω c).frame (fun _ => xs.length = 20+p) (fun _ _ h => h)).mono
    (fun _ h => ⟨h.1,h.2.imp_right (fun ne eq => ne ((rhs_eq xs t h.1).symm.trans eq))⟩)
    (fun _ _ h => h) le_rfl le_rfl le_rfl |>.bind'
  rintro ⟨r,v⟩
  apply (Spec.ret _).mono _ (fun _ _ h => h) le_rfl le_rfl le_rfl
  rintro _ ⟨hl,hr,hw⟩
  refine ⟨by simp [hl],by simp [hl],hr,?_⟩
  simpa only [List.take_append_drop] using hw

end
end MldsaGkr.Proof.Protocol.Physical
