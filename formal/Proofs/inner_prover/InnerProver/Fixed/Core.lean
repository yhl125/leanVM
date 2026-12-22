import InnerProver.Fixed.Origin
import MldsaGkr.Proof.Protocol.FamilyCore

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open MldsaGkr.Verifier (GadgetClaim)
open VerifierProgram

variable {h t inputs n : Nat}

/-- Include the joint draw so the first recorded point also has a public
origin. The stage-target messages come after this fragment. -/
def core (B : Predecessor (High h t) inputs) (C : Circuit inputs n) :
    Script (GadgetClaim × List (List E)) := do
  let bits := 4 + High h t
  let xs ← Script.sampleN (bits + Nat.clog 2 n)
  let c := nativeInitial bits n xs
  Script.sendE c.value
  chain B C c

def plan (h t : Nat) (C : Circuit inputs n) (i : Nat) : Plan :=
  let k := High h t
  schedule h t (layerCode C) (i + (4+k+Nat.clog 2 n)) (List.range' (i+4) k)

private theorem initial_point (raw : Nat → E) (k n i : Nat) :
    (nativeInitial (4+k) n ((List.range' i (4+k+Nat.clog 2 n)).map raw)).point =
      (List.range' (i+4) k).map raw := by
  have ht : (List.range' i (4+k+Nat.clog 2 n)).take (4+k) = List.range' i (4+k) := by
    rw [← List.range'_append]
    simpa only [List.length_range'] using
      List.take_left (l₁ := List.range' i (4+k)) (l₂ := List.range' (i+1*(4+k)) (Nat.clog 2 n))
  simp only [nativeInitial, ← List.map_take, ← List.map_drop, ht, List.drop_range', Nat.mul_one,
    Nat.add_sub_cancel_left]

theorem core_origin (raw : Nat → E) (i : Nat) (B : Predecessor (High h t) inputs)
    (C : Circuit inputs n) :
    let p := plan h t C i
    ∃ out pts, replay raw (core B C) i = some (p.stop,out,pts) ∧
      out.point = p.point.map raw ∧ pts = p.recorded.map (List.map raw) := by
  simp only [core, Script.bind_eq, replay_bind, replay_samples, Option.bind_some,
    Script.sendE, replay]
  exact chain_origin raw _ _ B C _ (initial_point raw (High h t) n i)

attribute [local irreducible] LeanVM.Protocol.Whir.Complete.Follows

/-- The four families use this same fragment. The caller supplies the
prescribed terminal table, never a condition on samples. -/
theorem core_complete (f : TerminalDraw.Family)
    (B : Predecessor (High h (memberBits f)) (inputWidth f))
    (ok : ∀ b j, table (E := E) ((net f).eval B) b j = prescribed f.live b j)
    (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b ∧ TrueClaim B b ∧
      a.2.map List.length = List.replicate (count (net f)) (High h (memberBits f)))
      (core B (net f)) (familyCore (h := h) f) cs := by
  let k := High h (memberBits f)
  let d := 4+k+Nat.clog 2 f.live
  simp only [core, familyCore, grindingBits, grindProofOfWork, ite_true,
    VerifierProgram.bind_eq, VerifierProgram.ret_bind]
  refine Follows.bind_of (Follows.sampleN_sampleN cs d) ?_
  rintro _ xs _ ⟨rfl, rfl, len⟩
  let r := fun i : Fin d => xs.getD i.val 0
  let c := initial (k := k) (n := f.live) r
    (publicValue (k := 4+k) (t := Nat.clog 2 f.live) f.live r)
  have wc : nativeInitial (4+k) f.live xs = wireClaim c :=
    (congrArg (nativeInitial (4+k) f.live) (ofFn_getD len).symm).trans (native_initial r)
  have hc : c.value = c.trueValue ((net f).eval B) := by
    have he := initial_eval ((net f).eval B) r c.value
    rw [show table (E := E) ((net f).eval B) = prescribed f.live from
      funext fun b => funext (ok b), prescribed_terminal_eval] at he
    exact he
  rw [wc]
  refine Follows.bind_of (Follows.sendE_readE _ _) ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  simp only [require, ite_true, VerifierProgram.ret_bind]
  exact chain_complete B (net f) c hc _

end MldsaGkr.Prover.Fixed
