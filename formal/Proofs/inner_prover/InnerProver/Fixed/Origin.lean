import InnerProver.Fixed.Chain
import InnerProver.Fixed.Tape

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open MldsaGkr.Verifier (GadgetClaim)

variable {k width live h t inputs n : Nat}

/-- The first draw is mapped through keccakLayerPoint and never enters the
point. The position challenges and the final batching draw also lie outside it. -/
theorem layer_origin (raw : Nat → E) (i : Nat) (L : Fin live → Gate width)
    (B : Predecessor k width) (c : GadgetClaim) :
    ∃ out, replay raw (layer L B c) i = some (i+1+k+Nat.clog 2 live+1, out) ∧
      out.point = (List.range' (i+1) k).map raw := by
  let a := (vector (n := live) c.weights).read
  let s := keccakLayerPoint (raw i)
  obtain ⟨v,hv⟩ := phase_origin raw (i+1) bindPairs savePairs (pairMsg (packWeights a))
    (vector (n := k) c.point).read (packTable (masks L B).read s).read
  obtain ⟨z,hz⟩ := phase_origin raw (i+1+k) PositionRow.bind Cache.mk
    (posMsg (sumE (keccakInstanceWeights s))) (fun _ => 0) (gather a v)
  dsimp only [s,a] at hv hz
  simp only [layer, Script.bind_eq, Script.pure_eq, replay_bind, replay_send,
    Script.sampleE, Script.sendE, replay, Option.bind_some, hv, hz]
  exact ⟨_, rfl, rfl⟩

theorem slots_origin (raw : Nat → E) (i : Nat) (B : Predecessor (High h t) 227)
    (c : GadgetClaim) :
    ∃ out, replay raw (slots B c) i = some (i+10,out) ∧
      out.point = c.point.take h ++ (List.range' i 10).map raw ++ c.point.drop (h+10) := by
  let pt := segments (h := h) (t := t) (vector c.point).read
  obtain ⟨v,hv⟩ := phase_origin raw i bindPairs store (pairMsg (fun _ : SelectionHandoff.Pred => 1))
    pt.slot (slotTable B (vector c.weights).read (vector c.mu).read pt).read
  dsimp only [pt] at hv
  simp only [slots, Script.bind_eq, Script.pure_eq, replay_bind, hv, Option.bind_some, replay]
  exact ⟨_, rfl, rfl⟩

structure Plan where
  stop : Nat
  point : List Nat
  recorded : List (List Nat)

/-- Absolute sample indices from the public layer code. Selection splices in
ten consecutive indices, retaining both sides. No witness or tape argument. -/
def schedule (h t : Nat) : List LayerOp → Nat → List Nat → Plan
  | [], i, ix => ⟨i,ix,[]⟩
  | (_,some gates) :: ops, i, ix =>
    let k := High h t
    let rest := schedule h t ops (i+1+k+Nat.clog 2 gates.length+1) (List.range' (i+1) k)
    {rest with recorded := ix :: rest.recorded}
  | (_,none) :: ops, i, ix =>
    schedule h t ops (i+10) (ix.take h ++ List.range' i 10 ++ ix.drop (h+10))

theorem chain_origin (raw : Nat → E) (i : Nat) (ix : List Nat)
    (B : Predecessor (High h t) inputs) (C : Circuit inputs n)
    (c : GadgetClaim) (hc : c.point = ix.map raw) :
    let p := schedule h t (layerCode C) i ix
    ∃ out pts, replay raw (chain B C c) i = some (p.stop,out,pts) ∧
      out.point = p.point.map raw ∧ pts = p.recorded.map (List.map raw) := by
  induction C generalizing i ix c with
  | input =>
    rw [chain_input, layerCode, schedule]
    exact ⟨c, [], rfl, hc, rfl⟩
  | @fixed _ live prev L ih =>
    obtain ⟨next,he,hp⟩ := layer_origin raw i L (prev.eval B) c
    obtain ⟨out,pts,hr,ho,hm⟩ := ih (i+1+High h t+Nat.clog 2 live+1) _ next hp
    simp only [chain_fixed, layerCode, schedule, List.length_map, List.length_ofFn, Script.bind_eq,
      Script.pure_eq, replay_bind, he, Option.bind_some, hr, replay, List.map_cons]
    exact ⟨_,_,rfl,ho,congrArg₂ List.cons hc hm⟩
  | select prev ih =>
    obtain ⟨next,he,hp⟩ := slots_origin raw i (prev.eval B) c
    rw [hc, ← List.map_take, ← List.map_drop, ← List.map_append, ← List.map_append] at hp
    simp only [chain_select, layerCode, schedule, Script.bind_eq, replay_bind, he, Option.bind_some]
    exact ih (i+10) _ next hp

end MldsaGkr.Prover.Fixed
