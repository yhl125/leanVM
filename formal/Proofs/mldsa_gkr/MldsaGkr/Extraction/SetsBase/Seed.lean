import MldsaGkr.Extraction.SetsBase.Replay
import MldsaGkr.Extraction.Seed

namespace MldsaGkr.Extraction.SetsBase
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open LeanVM.Protocol.Rom

variable (p : Params) (hp : Wide p)

theorem innerSeed_run_option (dg : Digest) (H : Bytes → Option Digest256)
    (F : KeccakState → Option KeccakState) :
    (Proof.Rom.Sets.innerSeed p hp dg).run H F = F (seedInput (Proof.Sets.Verify.iv p hp) dg) := by
  rfl

theorem innerSeed_run_append {dg : Digest} {ℓ' : Log} {seed : KeccakState}
    (h : (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ') (lookF ℓ') = some seed) (ℓ'' : Log) :
    (Proof.Rom.Sets.innerSeed p hp dg).run (lookH (ℓ' ++ ℓ'')) (lookF (ℓ' ++ ℓ'')) = some seed := by
  rw [innerSeed_run_option] at h ⊢
  exact lookF_append_of_some h _

theorem seed_freshI {dg : Digest} {ℓ₀ ℓ : Log} (hpre : ℓ₀ <+: ℓ) {seed : KeccakState}
    (hseed : (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ) (lookF ℓ) = some seed)
    (hs₀ : ((Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ₀) (lookF ℓ₀)).isSome = false) :
    ∃ j₀, ℓ₀.length ≤ j₀ ∧ OutAt ℓ j₀ seed ∧
      ∀ k, j₀ < k → (Proof.Rom.Sets.innerSeed p hp dg).run (lookH (ℓ.take k)) (lookF (ℓ.take k))
      = some seed := by
  rw [innerSeed_run_option] at hseed hs₀
  obtain ⟨j, hj, he, hn⟩ := (lookF_eq_some_iff _ _ _).mp hseed
  have first : FirstAt ℓ j (seedInput (Proof.Sets.Verify.iv p hp) dg) := ⟨hj, seed, he, hn⟩
  exact ⟨j, le_of_firstAt_none hpre first (Option.eq_none_of_isNone (Option.isSome_eq_false_iff.mp hs₀)),
    ⟨hj, _, he⟩, fun k hk ↦ (first.lookF_take hk).trans hseed⟩

end MldsaGkr.Extraction.SetsBase
