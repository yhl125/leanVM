import InnerProver.Assemble.Body
import InnerProver.Assemble.Fuel
import InnerProver.Inputs.All
import InnerProver.Coins.Rom

namespace MldsaGkr.Prover
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Complete
open Root

inductive Stop where
  | invalid
  | fuel
  | coordinate

abbrev Attempt := Except Stop Wire
def referenceFuel : Nat := 2 ^ (17 + 7)

section
variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

def attempt (n : Nat) (D : D32) (g : WordStack n) (fuel : Nat) : m Attempt := do
  if n = 0 ∨ 2 ^ 24 < n then return .error .invalid
  let seed ← F (seedInput MldsaGkr.Proof.Verify.iv (MldsaGkr.Verifier.pinDigest D))
  match ← runMarked (keccak256With F) F (program n D) (body n D (canonical n g)) seed fuel with
  | none => return .error .fuel
  | some (true, _) => return .error .coordinate
  | some (false, bs) => return .ok bs

-- A. No auxiliary copy of Rust's private position data is assumed.
def prove (n : Nat) (D : D32) (g : WordStack n) (fuel : Nat) : m (Option Wire) :=
  Except.toOption <$> attempt F n D g fuel

-- The same digest-reading executable as Replay.lean. Recompute the seed on verification.
def V (n : Nat) (D : D32) (bs : Wire) : m Bool := do
  let seed ← F (seedInput MldsaGkr.Proof.Verify.iv (MldsaGkr.Verifier.pinDigest D))
  runProofWithHash (keccak256With F) F (program n D) seed bs

def batchAttempt (n : Nat) (b : Batch n) (fuel : Nat) : m Attempt :=
  match buildStack n b with
  | none => pure (.error .invalid)
  | some g => attempt F n (statement b) g fuel

-- B. The capped batch is the only witness input.
def proveBatch (n : Nat) (b : Batch n) (fuel : Nat) : m (Option Wire) :=
  Except.toOption <$> batchAttempt F n b fuel

-- Keep the reason for none. Dropping the reason gives exactly prove or proveBatch
-- followed by V, with none counted as false. One execution and one shared oracle.
def trial (n : Nat) (D : D32) (prover : m Attempt) : m (Attempt × Bool) := do
  let a ← prover
  let ok ← match a.toOption with
    | none => pure false
    | some bs => V F n D bs
  return (a, ok)
end

private theorem produced (F : KeccakState → KeccakState) (n : Nat) (D : D32) (g : WordStack n)
    (f : Nat) (bs : Wire) :
    prove (m := Id) F n D g f = some bs ↔
      ¬ (n = 0 ∨ 2 ^ 24 < n) ∧
      runMarked (m := Id) (keccak256With F) F (program n D) (body n D (canonical n g))
        (F (seedInput MldsaGkr.Proof.Verify.iv (Verifier.pinDigest D))) f = some (false, bs) := by
  change Except.toOption (attempt (m := Id) F n D g f) = _ ↔ _
  unfold attempt
  split
  · simp_all [Except.toOption]
  · rename_i h
    rw [and_iff_right h]
    have bind_id {α β : Type} (x : Id α) (k : α → Id β) : (x >>= k) = k x := rfl
    simp only [bind_id]
    generalize runMarked (m := Id) _ _ _ _ _ _ = r
    rcases r with _ | ⟨_ | _, w⟩ <;> simp [Except.toOption, pure, Id]

theorem bytes_accepted (F : KeccakState → KeccakState) (n : Nat)
    (lo : 1 ≤ n) (hi : n ≤ 2 ^ 24) (D : D32) (g : WordStack n) (hg : Good n D g)
    (f : Nat) (bs : Wire) (h : prove (m := Id) F n D g f = some bs) :
    V (m := Id) F n D bs = true := by
  have follows := follows_body n lo hi D g hg
  let P := program n D
  let S := body n D (canonical n g)
  let seed := F (seedInput MldsaGkr.Proof.Verify.iv (Verifier.pinDigest D))
  let H := keccak256With (m := Id) F
  have bytes := erase_runMarked (m := Id) H F P S seed f
  rw [(produced F n D g f bs).mp h |>.2, LeanVM.Prover.runScript_eq_proveM, proveM_id] at bytes
  have grind : GrindThenSample P :=
    (Coins.program_bounds ((sizeGuard_iff n).mpr ⟨lo,hi⟩) (Verifier.pinDigest D)).1.grindThenSample
  have run := fun chal => runFrom_of_follows' _ chal (ofScript_agrees S []) follows
  refine runProof_prove H F P (Strategy.ofScript S 0) seed f grind ?_ (fun chal => (run chal).2)
    bytes.symm
  intro chal
  obtain ⟨_,ok,_,_,rfl⟩ := (run chal).1
  exact ok

theorem more_fuel (F : KeccakState → KeccakState) (n : Nat) (D : D32)
    (g : WordStack n) (f : Nat) (hf : referenceFuel ≤ f) (bs : Wire)
    (h : prove (m := Id) F n D g referenceFuel = some bs) :
    prove (m := Id) F n D g f = some bs := by
  obtain ⟨valid,ok⟩ := (produced F n D g referenceFuel bs).mp h
  exact (produced F n D g f bs).mpr ⟨valid, marked_more _ _ _ _ hf _ _ _ _ _ ok⟩

end MldsaGkr.Prover
