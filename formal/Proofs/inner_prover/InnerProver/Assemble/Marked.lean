import LeanVM.Prover.Refine

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Prover

abbrev Wire := LeanVM.Protocol.Compile.Proof

section
variable {m : Type → Type} [Monad m] (H : Wire → m Digest256) (F : KeccakState → m KeccakState)

-- LeanVM.Protocol.WithHash.runFromWithHash, carrying the terminal flag through byte edits.
def markedFrom (fuel : Nat) :
    VerifierProgram Bool → Option (Script Bool) → Sponge → List (Tree × Nat) →
      m (Option (Bool × Wire))
  | .ret _, S, _, _ =>
    pure (some ((match S with | some (.ret flag) => flag | _ => false), []))
  | .fail, _, _, _ => pure (some (false, []))
  | .read k, S, sp, cs => do
    let sp' ← absorb F sp (Script.msgOf S) dsObserve
    let r ← markedFrom fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (r.map (Prod.map id ((Script.msgOf S).toBytes ++ ·)))
  | .sample k, S, sp, cs => do
    let r ← squeeze F sp
    markedFrom fuel (k r.1) (Script.afterSample r.1 S) r.2 cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM F bits sp fuel with
    | none => pure none
    | some n =>
      let r ← absorbNonce F sp n
      let t ← markedFrom fuel k (Script.afterGrind S) r.2 cs
      pure (t.map (Prod.map id (n.toBytes ++ ·)))
  | .commit ht _ row k, S, sp, cs => do
    let tree ← buildTreeWithHash H ht (Script.wordOf S)
    let sp0 ← absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb F sp0 (digestHalves tree.root).2 dsObserve
    let r ← markedFrom fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (r.map (Prod.map id (digestBytes tree.root ++ ·)))
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some (false, []))
    | some (tree, row) => do
      let rows := ps.map fun q => tree.word (q % 2 ^ tree.height)
      let r ← markedFrom fuel (k rows) (Script.afterQuery rows S) sp cs
      pure (r.map (Prod.map id (· ++ tree.openingBytes row ps)))

theorem erase_markedFrom [LawfulMonad m] (fuel : Nat) (P : VerifierProgram Bool)
    (S : Option (Script Bool)) (sp : Sponge) (cs : List (Tree × Nat)) :
    (Option.map Prod.snd <$> markedFrom H F fuel P S sp cs) =
      runFromWithHash H F fuel P S sp cs := by
  induction P generalizing S sp cs with
  | ret | fail => simp [markedFrom,runFromWithHash]
  | sample k ih => simp [markedFrom,runFromWithHash,ih]
  | read k ih | commit _ _ _ _ ih =>
    simp only [markedFrom,runFromWithHash,map_bind,map_pure,← ih,bind_map_left,
      Option.map_map,Function.comp_def,Prod.map_snd]
  | grind bits k ih =>
    rw [markedFrom,runFromWithHash,map_bind]
    congr 1
    funext x
    cases x with
    | none => simp
    | some n =>
      simp only [map_bind,map_pure,← ih,bind_map_left,Option.map_map,Function.comp_def,Prod.map_snd]
  | query i ps k ih =>
    rw [markedFrom,runFromWithHash]
    cases cs[i]? with
    | none => simp
    | some v =>
      obtain ⟨tree,row⟩ := v
      simp only [map_bind,map_pure,← ih,bind_map_left,Option.map_map,Function.comp_def,Prod.map_snd]
end

def runMarked {m : Type → Type} [Monad m] (H : Wire → m Digest256)
    (F : KeccakState → m KeccakState) (P : VerifierProgram Bool) (S : Script Bool)
    (seed : KeccakState) (fuel : Nat) : m (Option (Bool × Wire)) :=
  markedFrom H F fuel P (some S) ⟨seed, [], none⟩ []

theorem erase_runMarked {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Wire → m Digest256) (F : KeccakState → m KeccakState)
    (P : VerifierProgram Bool) (S : Script Bool) (seed : KeccakState) (fuel : Nat) :
    (Option.map Prod.snd <$> runMarked H F P S seed fuel) =
      LeanVM.Prover.runScriptWithHash H F P S seed fuel :=
  erase_markedFrom H F fuel P (some S) _ _

end MldsaGkr.Prover
