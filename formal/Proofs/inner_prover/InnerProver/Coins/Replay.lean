import InnerProver.Coins.Tape
import LeanVM.Prover.Refine

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

open LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script Tree runScriptWithHash runScript_eq_proveM)

-- Extend Compile/Rom/Prover.simulateQ_proveFromM to the recorded squeezes.
theorem simulate_tapeFrom {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl KeccakCalls m) (S : Strategy) (f : ℕ) {α : Type}
    (P : VerifierProgram α) (sp : Sponge) (h : List Ev) (cs : List (Tree × ℕ)) :
    simulateQ impl (tapeFrom callKeccak256 callKeccakF1600 S f P sp h cs) =
      tapeFrom (implH impl) (implF impl) S f P sp h cs := by
  induction P generalizing sp h cs with
  | ret | fail => simp [tapeFrom]
  | read k ih => simp only [tapeFrom,simulateQ_bind,simulateQ_absorb,simulateQ_map,ih]
  | sample k ih => simp only [tapeFrom,simulateQ_bind,simulateQ_squeeze,simulateQ_map,ih]
  | grind b k ih =>
    simp only [tapeFrom,simulateQ_bind,simulateQ_findNonceM]
    congr 1
    funext o
    cases o <;> simp only [simulateQ_pure,simulateQ_bind,simulateQ_absorbNonce,simulateQ_map,ih]
  | commit _ _ _ _ ih =>
    simp only [tapeFrom,simulateQ_bind,simulateQ_buildTreeM,simulateQ_absorb,simulateQ_map,ih]
  | query i ps k ih =>
    simp only [tapeFrom]
    split <;> simp only [simulateQ_pure,simulateQ_map,ih]

theorem simulate_tape {m : Type → Type} [Monad m] [LawfulMonad m]
    (impl : QueryImpl KeccakCalls m) (d : Digest256) (P : VerifierProgram Bool)
    (S : Strategy) (f : ℕ) :
    simulateQ impl (tape d P S f) =
      (implF impl (seedInput Proof.Verify.iv d) >>= fun seed ↦
        tapeFrom (implH impl) (implF impl) S f P ⟨seed,[],none⟩ [] []) := by
  rw [tape,simulateQ_bind,simulateQ_seedRun]
  simp only [simulate_tapeFrom,Proof.Rom.innerSeed,Seed.run,Seed.hsRun,pure_bind]

theorem erase_script {m : Type → Type} [Monad m] [LawfulMonad m]
    (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)
    (P : VerifierProgram Bool) {β : Type} (script : Script β) (seed : KeccakState) (f : ℕ) :
    Prod.fst <$> tapeFrom H F (Strategy.ofScript script 0) f P ⟨seed,[],none⟩ [] [] =
      runScriptWithHash H F P script seed f := by
  rw [erase_tapeFrom,runScript_eq_proveM]
  rfl

-- Any completion of the final log gives the identical raw tape and Option of bytes.
-- The final log can include the subsequent verifier queries.
theorem replay_tape {d : Digest256} {P : VerifierProgram Bool} {β : Type} (script : Script β)
    {f : ℕ} {z : Recorded × Log}
    (hz : z ∈ support ((simulateQ loggedRO (tape d P (Strategy.ofScript script 0) f)).run []))
    {l : Log} (hl : z.2 <+: l) (H : Bytes → Digest256) (F : KeccakState → KeccakState)
    (hH : ∀ x u, lookH l x = some u → H x = u) (hF : ∀ x u, lookF l x = some u → F x = u) :
    let seed := F (seedInput Proof.Verify.iv d)
    tapeFrom (m := Id) H F (Strategy.ofScript script 0) f P ⟨seed,[],none⟩ [] [] = z.1 ∧
    runScriptWithHash (m := Id) H F P script seed f = z.1.1 := by
  intro seed
  have hr := (simulateQ_look_of_mem_support _ _ _ hz).2 l hl
  have he := simulateQ_id_of_look l H F hH hF _ _ hr
  rw [simulate_tape] at he
  refine ⟨he, ?_⟩
  rw [← erase_script]
  exact congrArg Prod.fst he

end MldsaGkr.Prover.Coins
