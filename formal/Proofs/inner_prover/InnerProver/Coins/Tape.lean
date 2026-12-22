import InnerProver.Coins.Rpm

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

open LeanVM.Protocol.KeccakHash
open LeanVM.Prover (Tree buildTreeWithHash findNonceM)

-- Instrument Compile/Rom/Prover.proveFromM. Record every squeeze,
-- including the one after a grind. A failed search retains the raw prefix.
abbrev Recorded := Option Bytes × List E

section
variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

def tapeFrom (S : Strategy) (fuel : ℕ) {α : Type} :
    VerifierProgram α → Sponge → List Ev → List (Tree × ℕ) → m Recorded
  | .ret _, _, _, _ | .fail, _, _, _ => pure (some [], [])
  | .read k, sp, h, cs => do
    let sp' ← Compile.absorb F sp (S.msg h) dsObserve
    (fun r ↦ (r.1.map ((S.msg h).toBytes ++ ·), r.2)) <$>
      tapeFrom S fuel (k (S.msg h)) sp' (h ++ [Ev.read (S.msg h)]) cs
  | .sample k, sp, h, cs => do
    let r ← squeeze F sp
    (fun t ↦ (t.1, r.1 :: t.2)) <$> tapeFrom S fuel (k r.1) r.2 (h ++ [Ev.sample r.1]) cs
  | .grind bits k, sp, h, cs => do
    match ← findNonceM F bits sp fuel with
    | none => pure (none, [])
    | some n => do
      let r ← absorbNonce F sp n
      (fun t ↦ (t.1.map (n.toBytes ++ ·), t.2)) <$>
        tapeFrom S fuel k r.2 (h ++ [Ev.grind bits]) cs
  | .commit ht w row k, sp, h, cs => do
    let tree ← buildTreeWithHash H ht (S.word h)
    let sp0 ← Compile.absorb F sp (digestHalves tree.root).1 dsObserve
    let sp1 ← Compile.absorb F sp0 (digestHalves tree.root).2 dsObserve
    (fun r ↦ (r.1.map (digestBytes tree.root ++ ·), r.2)) <$>
      tapeFrom S fuel k sp1 (h ++ [Ev.commit ht w (S.word h)]) (cs ++ [(tree,row)])
  | .query i ps k, sp, h, cs => match cs[i]? with
    | none => pure (some [], [])
    | some (tree, row) =>
      let rows := ps.map fun q ↦ tree.word (q % 2 ^ tree.height)
      (fun r ↦ (r.1.map (· ++ tree.openingBytes row ps), r.2)) <$>
        tapeFrom S fuel (k rows) sp (h ++ [Ev.query rows]) cs

theorem erase_tapeFrom [LawfulMonad m] (S : Strategy) (f : ℕ) {α : Type} (P : VerifierProgram α)
    (sp : Sponge) (h : List Ev) (cs : List (Tree × ℕ)) :
    Prod.fst <$> tapeFrom H F S f P sp h cs = proveFromM H F S f P sp h cs := by
  induction P generalizing sp h cs with
  | ret | fail => simp [tapeFrom,proveFromM]
  | read k ih | commit _ _ _ _ ih =>
    simp only [tapeFrom,proveFromM,map_bind,Functor.map_map,← ih,bind_map_left]
    simp only [← bind_pure_comp]
  | sample k ih => simp [tapeFrom,proveFromM,ih]
  | grind b k ih =>
    rw [tapeFrom,proveFromM,map_bind]
    congr 1
    funext x
    cases x with
    | none => simp
    | some n =>
      simp only [map_bind,Functor.map_map,← ih,bind_map_left]
      simp only [← bind_pure_comp]
  | query i ps k ih =>
    rw [tapeFrom,proveFromM]
    cases cs[i]? with
    | none => simp
    | some v =>
      obtain ⟨tree,row⟩ := v
      simp only [Functor.map_map,← ih,bind_map_left]
      simp only [← bind_pure_comp]
end

def tape (d : Digest256) (P : VerifierProgram Bool) (S : Strategy) (f : ℕ) :
    OracleComp KeccakCalls Recorded := do
  let seed ← (Proof.Rom.innerSeed d).run callKeccak256 callKeccakF1600
  tapeFrom callKeccak256 callKeccakF1600 S f P ⟨seed,[],none⟩ [] []

theorem erase_tape (d : Digest256) (P : VerifierProgram Bool) (S : Strategy) (f : ℕ) :
    Prod.fst <$> tape d P S f = attempt d P S f := by
  simp only [tape, attempt, map_bind, erase_tapeFrom,proveM]

end MldsaGkr.Prover.Coins
