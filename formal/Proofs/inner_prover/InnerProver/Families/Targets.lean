import InnerProver.Fixed.All
import MldsaGkr.Proof.Protocol.FrontData

namespace MldsaGkr.Prover.Families

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol
open MldsaGkr.Verifier (GadgetClaim)
open VerifierProgram

variable {h t w : Nat}

-- Use the frozen partition identity behind StageTargets.bf_target_false.
local macro "stagePartition" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.StageTargets `MldsaGkr.Proof.Protocol.stage_partition))

/-- The three high bits of the ten-bit slot choose the stage. The other
coordinates remain inside each term of stageValue. -/
theorem stage_dot (c : Claim E (High h t) w) (B : Predecessor (High h t) w) :
    dot (eqKernel (((List.ofFn c.point).drop (h+7)).take 3)) (List.ofFn (stageValue c B)) =
      c.trueValue B := by
  have len : (((List.ofFn c.point).drop (h+7)).take 3).length = 3 := by
    simp [High]
    omega
  rw [dot_full (n := 8) _ _ (by rw [len]; rfl) (List.length_ofFn ..), stagePartition]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  rfl

/-- Keep the typed evaluated claim as well as the exact target vector. -/
def TrueInput (g : Stack (2^(4+h))) (f : Family) (v : InputsMsg) : Prop :=
  ∃ c : Claim E (High h (memberBits f)) (inputWidth f),
    v.1 = wireClaim c ∧ c.value = c.trueValue (inputs g f) ∧
    targetsPass (4+h) (stage f) v.1 v.2 ∧
    v.2 = if stage f = .pw then [c.value] else List.ofFn (stageValue c (inputs g f))

/-- Only butterflies send scalars here. The pointwise layer reuses the value already in the claim. -/
def finish (g : Stack (2^(4+h))) (f : Family) (v : GadgetClaim) : Script InputsMsg := do
  if stage f = .pw then return (v, [v.value])
  let c : Claim E (High h (memberBits f)) (inputWidth f) :=
    ⟨v.value, (Fixed.vector v.point).read, (Fixed.vector v.mu).read, (Fixed.vector v.weights).read⟩
  let vs := List.ofFn (stageValue c (inputs g f))
  Script.sendList vs
  return (v, vs)

attribute [local irreducible] LeanVM.Protocol.Whir.Complete.Follows

theorem finish_complete (g : Stack (2^(4+h))) (f : Family) (v : GadgetClaim)
    (hv : Fixed.TrueClaim (inputs g f) v) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a = b ∧ TrueInput g f b)
      (finish g f v) (readTargets (4+h) (stage f) v) cs := by
  obtain ⟨c,rfl,truth⟩ := hv
  by_cases pw : stage f = .pw
  · simp only [finish, readTargets, pw, ite_true]
    exact Follows.ret_ret ⟨rfl, rfl, c, rfl, truth, by simp [targetsPass, pw], by simp [pw, wireClaim]⟩
  · have pass := (stage_dot c (inputs g f)).trans truth.symm
    have send := Follows.sendList_readN cs (List.ofFn (stageValue c (inputs g f)))
    rw [List.length_ofFn] at send
    simp only [finish, readTargets, pw, ite_false, wireClaim, Fixed.vector_ofFn]
    refine Follows.bind_of send ?_
    rintro _ _ _ ⟨rfl,rfl⟩
    simp only [show 4+h-4 = h by omega, VerifierProgram.require, ite_eq_left pass,
      VerifierProgram.bind_eq, VerifierProgram.ret_bind]
    exact Follows.ret_ret ⟨rfl, rfl, c, rfl, truth, by
      simp only [targetsPass, pw, ite_false, List.length_ofFn, show 4+h-4 = h by omega]
      exact ⟨trivial,pass⟩, by simp only [pw,ite_false]⟩

end MldsaGkr.Prover.Families
