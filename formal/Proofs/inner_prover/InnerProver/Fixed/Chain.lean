import InnerProver.Fixed.Slots

namespace MldsaGkr.Prover.Fixed

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Reduction TerminalDraw FixedProjection GadgetLayer
open MldsaGkr.Proof.Protocol

open MldsaGkr.Verifier (GadgetClaim)

variable {h t inputs n : Nat}

private def saved {k : Nat} (B : Predecessor k n) : Cache (Predecessor k n) :=
  let tab := Vector.ofFn fun v => Vector.ofFn fun i => Vector.ofFn (B v i)
  ⟨fun v i => ((tab.get v).get i).get⟩

private theorem saved_eq {k : Nat} (B : Predecessor k n) : (saved B).read = B := by
  funext v i j
  simp only [saved, Vector.get_ofFn]

private def selectRows (B : Predecessor (High h t) 227) : Cache (Predecessor (High h t) 234) :=
  let forms := Vector.ofFn fun s => Vector.ofFn (formAt s)
  ⟨fun v =>
    let f := (forms.get ((packedIndex h t).symm v).2.1).get
    fun i j => _root_.Gadget.Netlist.parity (readRow (B v i)) (f j)⟩

private theorem selectRows_eq (B : Predecessor (High h t) 227) : (selectRows B).read = fourth B := by
  funext v i j
  simp only [selectRows, Vector.get_ofFn]
  rfl

/-- Build the Boolean tables forwards and the prover backwards. Retain only
the incoming point of an ordinary edge. The selection edge has no entry. -/
private def prepare (B : Predecessor (High h t) inputs) :
    {m : Nat} → Circuit inputs m →
      Predecessor (High h t) m × (GadgetClaim → Script (GadgetClaim × List (List E)))
  | _, .input => ((saved B).read, fun c => .ret (c, []))
  | _, .fixed prev L =>
    let (rows, run) := prepare B prev
    let gates := (store L).read
    ((saved fun v i j => output (gates j) rows v i).read, fun c => do
      let incoming := c.point
      let next ← layer gates rows c
      let (out, points) ← run next
      return (out, incoming :: points))
  | _, .select prev =>
    let (rows, run) := prepare B prev
    ((saved (selectRows rows).read).read, fun c => do run (← slots rows c))

private theorem prepared (B : Predecessor (High h t) inputs) (C : Circuit inputs n) :
    (prepare B C).1 = C.eval B := by
  induction C <;> simp only [prepare, Circuit.eval, saved_eq, store_eq, selectRows_eq, *]

def chain (B : Predecessor (High h t) inputs) (C : Circuit inputs n) (c : GadgetClaim) :
    Script (GadgetClaim × List (List E)) :=
  (prepare B C).2 c

theorem chain_input (B : Predecessor (High h t) inputs) (c : GadgetClaim) :
    chain B .input c = .ret (c, []) := rfl

theorem chain_fixed {live : Nat} (B : Predecessor (High h t) inputs)
    (C : Circuit inputs n) (L : Fin live → Gate n) (c : GadgetClaim) :
    chain B (.fixed C L) c = (do
      let next ← layer L (C.eval B) c
      let (out, points) ← chain B C next
      return (out, c.point :: points)) := by
  simp only [chain, prepare, prepared, store_eq]

theorem chain_select (B : Predecessor (High h t) inputs) (C : Circuit inputs 227)
    (c : GadgetClaim) :
    chain B (.select C) c = (do chain B C (← slots (C.eval B) c)) := by
  simp only [chain, prepare, prepared]

def count : {m : Nat} → Circuit inputs m → Nat
  | _, .input => 0
  | _, .fixed prev _ => count prev + 1
  | _, .select prev => count prev

-- Keep the elaborator from normalizing 47 sends when composing simulations.
attribute [local irreducible] LeanVM.Protocol.Whir.Complete.Follows

theorem chain_complete (B : Predecessor (High h t) inputs) (C : Circuit inputs n)
    (c : Claim E (High h t) n) (hc : c.value = c.trueValue (C.eval B)) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b ∧ TrueClaim B b ∧
        a.2.map List.length = List.replicate (count C) (High h t))
      (chain B C (wireClaim c)) ((layerCode C).foldlM (layerStep (4+h)) (wireClaim c)) cs := by
  induction C with
  | input =>
    rw [chain_input, layerCode, List.foldlM_nil]
    exact Follows.ret_ret ⟨rfl, rfl, ⟨c, rfl, hc⟩, rfl⟩
  | fixed prev L ih =>
    rw [chain_fixed, layerCode, List.foldlM_cons, layerStep]
    simp only [Claim.trueValue, Circuit.eval, scalar_output] at hc
    refine Follows.bind_of (fixed_complete L (prev.eval B) c hc cs) ?_
    rintro cs₁ _ _ ⟨rfl, rfl, next, rfl, good⟩
    rw [← VerifierProgram.bind_ret ((layerCode prev).foldlM (layerStep (4+h)) (wireClaim next))]
    refine Follows.bind_of (ih next good) ?_
    rintro _ _ _ ⟨rfl, eq, out, lens⟩
    exact Follows.ret_ret ⟨rfl, eq, out, by
      simp only [count, List.map_cons, wireClaim, List.length_ofFn, lens, List.replicate_succ]⟩
  | select prev ih =>
    rw [chain_select, layerCode, List.foldlM_cons, layerStep]
    refine Follows.bind_of (slots_complete (prev.eval B) c hc cs) ?_
    rintro _ _ _ ⟨rfl, rfl, next, rfl, good⟩
    exact ih next good

end MldsaGkr.Prover.Fixed
