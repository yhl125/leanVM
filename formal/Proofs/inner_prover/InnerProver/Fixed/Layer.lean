import InnerProver.Fixed.Tables
import MldsaGkr.Proof.Protocol.LayerChain

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open MldsaGkr.Verifier (GadgetClaim fixedLayer)
open VerifierProgram

variable {k width live : Nat}

/-- Same scatter as Verifier.Gadget.fixedLayer, including repeated taps. -/
def scatter (width : Nat) (gates : List GateTaps) (us : List E) (β : E) : List E :=
  let add := fun (a : Array E) (ts : List Nat) (w : E) =>
    ts.foldl (fun acc i => acc.modify i (· + w)) a
  ((gates.zip (eqKernel us)).foldl (fun a (g,w) =>
    add (add (add a g.1 w) g.2.1 (w*β)) g.2.2 (w*β*β)) (Array.replicate width 0)).toList

theorem scatter_eq (L : Fin live → Gate width) (u : Local live → E) (β : E) :
    scatter width ((List.ofFn L).map wireGate) (List.ofFn u) β = List.ofFn (newWeights L u β) :=
  fixed_weights L u β

def layer (L : Fin live → Gate width) (B : Predecessor k width) (c : GadgetClaim) :
    Script GadgetClaim := do
  let m := (masks L B).read
  let r := (vector (n := k) c.point).read
  let a := (vector (n := live) c.weights).read
  Script.sendList (List.ofFn (coefficients m r a).read)
  let s := keccakLayerPoint (← Script.sampleE)
  let μ := keccakInstanceWeights s
  let (rs, v) ← phase bindPairs savePairs (pairMsg (packWeights a)) r (packTable m s).read
  let (us, z) ← phase PositionRow.bind Cache.mk (posMsg (sumE μ)) (fun _ => 0) (gather a v)
  Script.sendE z.z
  Script.sendE z.x
  Script.sendE z.y
  let β ← Script.sampleE
  return ⟨z.z + β*(z.x + β*z.y), μ, rs, scatter width ((List.ofFn L).map wireGate) us β⟩

def TrueClaim (B : Predecessor k width) (out : GadgetClaim) : Prop :=
  ∃ c : Claim E k width, out = wireClaim c ∧ c.value = c.trueValue B

private theorem operands (L : Fin live → Gate width) (B : Predecessor k width)
    (r : Fin k → E) (u : Local live → E) (s β : E) :
    let z := actual L B s r u
    TrueClaim B ⟨z 0 + β*(z 1 + β*z 2), keccakInstanceWeights s, List.ofFn r,
      scatter width ((List.ofFn L).map wireGate) (List.ofFn u) β⟩ := by
  intro z
  refine ⟨⟨batch z β,r,laneWeight s,newWeights L u β⟩,?_,transpose_eval L B s r u β⟩
  have e : batch z β = z 0 + β*(z 1 + β*z 2) := by
    simp [batch, Sumcheck.powers_eval, Fin.sum_univ_succ]
    ring
  rw [scatter_eq, gadget_laneWeights, e]
  rfl

attribute [local irreducible] LeanVM.Protocol.Whir.Complete.Follows
theorem fixed_complete (L : Fin live → Gate width) (B : Predecessor k width)
    (c : Claim E k live) (h : c.value = incoming L B c.point c.weights c.mu) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a = b ∧ TrueClaim B b)
      (layer L B (wireClaim c)) (fixedLayer width ((List.ofFn L).map wireGate) (wireClaim c)) cs := by
  simp only [layer, fixedLayer, wireClaim, vector_ofFn, List.length_map, List.length_ofFn, layerLog]
  have send := Follows.sendList_readN cs (List.ofFn (coefficients (masks L B).read c.point c.weights).read)
  rw [List.length_ofFn] at send
  refine Follows.bind_of send ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  simp only [gadget_projection, projection_eq, h, require, ite_true, grindingBits,
    grindProofOfWork, VerifierProgram.bind_eq, VerifierProgram.ret_bind]
  refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
  rintro _ t _ ⟨rfl,rfl⟩
  let s := keccakLayerPoint t
  rw [eval_coefficients, ← pack_start_eq, packTable_eq]
  refine Follows.bind_of (pack_complete savePairs savePairs_eq _ _ _ _) ?_
  rintro _ ⟨xs,v⟩ ⟨rs,y⟩ ⟨rfl,hrs,len,hv,hy⟩
  dsimp only at hrs len hv hy
  subst xs y v
  let r := fun i : Fin k => rs.getD i.val 0
  rw [gather_eq, pack_end_eq, gadget_kappa]
  refine Follows.bind_of (position_complete _ _ _) ?_
  rintro _ ⟨zs,z⟩ ⟨us,w⟩ ⟨rfl,hus,ulen,hz,hw⟩
  dsimp only at hus ulen hz hw
  subst zs w z
  let u := fun i : Local live => us.getD i.val 0
  have ru : List.ofFn u = us := ofFn_getD ulen
  have rr : List.ofFn r = rs := ofFn_getD len
  have de : dot (eqKernel us) (List.ofFn c.weights) = localWeight c.weights u :=
    (congrArg (fun p => dot (eqKernel p) (List.ofFn c.weights)) ru.symm).trans
      (fixed_local_weight c.weights u)
  simp only [de, position_end_eq]
  refine Follows.bind_of (Follows.sendE_readE _ _) ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  refine Follows.bind_of (Follows.sendE_readE _ _) ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  refine Follows.bind_of (Follows.sendE_readE _ _) ?_
  rintro _ _ _ ⟨rfl,rfl⟩
  simp only [gateValue, u, ite_true, VerifierProgram.ret_bind]
  refine Follows.bind_of (Follows.sampleE_sampleE _) ?_
  rintro _ β _ ⟨rfl,rfl⟩
  apply Follows.ret_ret
  refine ⟨rfl, rfl, ?_⟩
  have ok := operands L B r u s β
  dsimp only at ok
  rw [rr, ru] at ok
  exact ok

end MldsaGkr.Prover.Fixed
