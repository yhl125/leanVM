import MldsaGkr.Verifier.Schedule
import MldsaGkr.Proof.Rom.Seeds
import LeanVM.Protocol.Verifier.Cost

namespace MldsaGkr.Proof.Rom
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec

private def absorbCost (k : Nat) (next : Nat → Nat) :=
  if k = 4 then next 1 + 1 else next (k+1)

/-- Permutations spent by the schedule from the given pending count and cached challenge. -/
def duplexCost : List Op → Nat → Bool → Nat
  | [], _, _ => 0
  | .read :: t, k, g => absorbCost k (fun j => duplexCost t j g)
  | .draw :: t, k, g => if g then duplexCost t k false else duplexCost t 0 false + 1
  | .work _ :: t, k, _ => absorbCost k (fun _ => duplexCost t 0 true + 1)
  | .commit _ _ :: t, k, g => absorbCost k (fun i => absorbCost i (fun j => duplexCost t j g))
  | .query :: t, k, g => duplexCost t k g

def pathHashes : Nat → List Whir.Level → Nat
  | _, [] => 0
  | μ, lv :: ls => lv.queries * (1 + (μ - lv.fold + lv.logInvRate)) + pathHashes (μ-lv.fold) ls

variable {α β : Type} {b : Nat} {Q : α → Prop} {ops : List Op}

private theorem absorb_bound (sp : Sponge) (x : E) (tag : Nat)
    (f : Sponge → OracleComp KeccakCalls β) (next : Nat → Nat) (hk : sp.pending.length ≤ 4)
    (hf : ∀ sp', sp'.ground = sp.ground → sp'.pending.length ≤ 4 →
      IsTotalQueryBound (f sp') (next sp'.pending.length + b)) :
    IsTotalQueryBound (Compile.absorb callKeccakF1600 sp x tag >>= f)
      (absorbCost sp.pending.length next + b) := by
  rw [absorb_bind]; unfold absorbCost
  split
  · rw [Nat.add_right_comm]
    exact isTotalQueryBound_queryF_bind _ fun st => hf ⟨st,[(x,tag)],sp.ground⟩ rfl (by simp)
  · rename_i h4
    simpa using hf {sp with pending := sp.pending ++ [(x,tag)]} rfl (by simp; lia)

def frontOp (height : Nat) : Op → Bool
  | .commit ht _ => ht ≤ height
  | .query => false
  | _ => true

/-- Interpret the query-free prefix, stopping immediately on any rejecting branch. -/
theorem prefix_bound {P : VerifierProgram α} (hf : Fits Q ops P)
    (k : α → VerifierProgram β) (height b : Nat)
    (ok : ops.all (frontOp height))
    (s : VerifierProgramState) (hk : s.sponge.pending.length ≤ 4)
    (hs : ∀ r ∈ s.roots, r.2.1 ≤ height)
    (tail : ∀ a, Q a → ∀ st : VerifierProgramState, st.sponge.pending.length ≤ 4 →
      (∀ r ∈ st.roots, r.2.1 ≤ height) →
      IsTotalQueryBound (runWithHash callKeccak256 callKeccakF1600 (k a) st) b) :
    IsTotalQueryBound (runWithHash callKeccak256 callKeccakF1600 (P.bind k) s)
      (duplexCost ops s.sponge.pending.length s.sponge.ground.isSome + b) := by
  induction hf generalizing s with
  | ret ha => simpa [duplexCost, VerifierProgram.bind] using tail _ ha s hk hs
  | fail => trivial
  | read _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [VerifierProgram.bind, runWithHash, duplexCost]
    split
    · apply absorb_bound _ _ _ _ _ hk
      intro sp hg hlen
      rw [← hg]
      exact ih _ ok.2 _ hlen hs
    · trivial
  | draw _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [VerifierProgram.bind, runWithHash, duplexCost]
    cases hg : s.sponge.ground with
    | none =>
      rw [squeeze_bind hg]
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_right_comm _ 1 b]
      exact isTotalQueryBound_queryF_bind _ fun _ => ih _ ok.2 _ (by simp) hs
    | some c =>
      rw [squeeze_bind_ground hg]
      exact ih _ ok.2 _ hk hs
  | work _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [VerifierProgram.bind, runWithHash, duplexCost]
    split
    · rw [absorbNonce_bind]
      apply absorb_bound _ _ _ _ _ hk
      intro sp _ _
      rw [Nat.add_right_comm _ 1 b]
      apply isTotalQueryBound_queryF_bind
      intro st
      dsimp only
      split
      · exact ih ok.2 _ (by simp) hs
      · trivial
    · trivial
  | commit _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at ok
    simp only [VerifierProgram.bind, runWithHash, duplexCost]
    split
    · split
      · apply absorb_bound _ _ _ _ _ hk
        intro sp hg hlen
        apply absorb_bound _ _ _ _ _ hlen
        intro sp' hg' hlen'
        rw [← hg, ← hg']
        apply ih ok.2 _ hlen'
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · exact hs _ hr
        · rw [List.mem_singleton.mp hr]
          exact decide_eq_true_eq.mp ok.1
      · trivial
    · trivial
  | query => simp [frontOp] at ok

end MldsaGkr.Proof.Rom
