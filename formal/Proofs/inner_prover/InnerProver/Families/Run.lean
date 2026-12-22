import InnerProver.Families.Terminal
import InnerProver.Families.Targets

namespace MldsaGkr.Prover.Families

open LeanVM.Parameters LeanVM.Protocol.Compile
open LeanVM.Prover (Script)
open LeanVM.Protocol.Whir.Complete
open MldsaGkr.Bridge.Records (Stack)
open MldsaGkr.Bridge.InnerRelation (BFTables PWTable)
open MldsaGkr.Reduction TerminalDraw GadgetLayer
open MldsaGkr.Proof.Protocol

variable {h : Nat}

/-- Indices here are forward indices. The verifier and the script run the list backwards. -/
theorem selection_index (f : Family) :
    ((layerCode (net f)).reverse.zipIdx.filterMap fun (op,i) =>
      if op.2.isNone then some (i,op.1) else none) =
      if stage f = .pw then [] else [(3,227)] := by
  cases f <;> rfl

theorem fixed_count (f : Family) :
    Fixed.count (net f) = if stage f = .pw then 13 else 8 := by
  cases f <;> rfl

def runFamily (g : Stack (2^(4+h))) (f : Family) : Script (InputsMsg × List (List E)) := do
  let (c, pts) ← Fixed.core (inputs g f) (net f)
  let v ← finish g f c
  return (v, pts)

-- This identity includes NativeLayers.step_eq_native and the indexed selection test.
local macro "fragCore" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `MldsaGkr.Proof.Protocol.Gadget `MldsaGkr.Proof.Protocol.frag_core))

attribute [local irreducible] LeanVM.Protocol.Whir.Complete.Follows

theorem family_complete (g : Stack (2^(4+h))) (f : Family)
    (ok : ∀ b j, table (E := E) ((net f).eval (inputs g f)) b j = prescribed f.live b j)
    (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b ∧ TrueInput g f b ∧
        a.2.map List.length = List.replicate (Fixed.count (net f)) (High h (memberBits f)))
      (runFamily g f) (Verifier.gadgetFrag (4+h) (stage f)) cs := by
  rw [runFamily, fragCore]
  refine Follows.bind_of (Fixed.core_complete f (inputs g f) ok cs) ?_
  rintro _ ⟨c,pts⟩ _ ⟨rfl,rfl,hc,hp⟩
  rw [← VerifierProgram.bind_ret (readTargets _ _ _)]
  refine Follows.bind_of (finish_complete g f c hc _) ?_
  rintro _ _ _ ⟨rfl,rfl,hv⟩
  exact Follows.ret_ret ⟨rfl,rfl,hv,hp⟩

def runList (g : Stack (2^(4+h))) : List Family → Script (List InputsMsg × List (List E))
  | [] => .ret ([], [])
  | f :: fs => do
    let (v, pts) ← runFamily g f
    let (vs, rest) ← runList g fs
    return (v :: vs, pts ++ rest)

def lengths (h : Nat) (fs : List Family) : List Nat :=
  fs.flatMap fun f => List.replicate (Fixed.count (net f)) (High h (memberBits f))

theorem list_complete (g : Stack (2^(4+h))) (bf : BFTables g) (pw : PWTable g)
    (fs : List Family) (cs : Commits) :
    Follows (fun cs' a b => cs' = cs ∧ a.1 = b ∧ List.Forall₂ (TrueInput g) fs b ∧
        a.2.map List.length = lengths h fs)
      (runList g fs) (familyInputs (4+h) fs) cs := by
  induction fs with
  | nil => exact Follows.ret_ret ⟨rfl,rfl,.nil,rfl⟩
  | cons f fs ih =>
    rw [runList, familyInputs, List.mapM_cons]
    refine Follows.bind_of (family_complete g f (terminal_table g bf pw f) cs) ?_
    rintro _ ⟨v,pts⟩ _ ⟨rfl,rfl,hv,hp⟩
    refine Follows.bind_of ih ?_
    rintro _ ⟨vs,rest⟩ _ ⟨rfl,rfl,hvs,hr⟩
    exact Follows.ret_ret ⟨rfl,rfl,.cons hv hvs, by
      dsimp only at hp hr
      rw [List.map_append, hp, hr]; rfl⟩

end MldsaGkr.Prover.Families
