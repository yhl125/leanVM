import LeanVM.Protocol.Compile.Rom.Complete
import MldsaGkr.Proof.Verify

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

-- The seed and the observation-only flushes cannot introduce a nonce key.
theorem seed_not_nonce (d : Digest256) (f : ℕ) :
    keyOf f (seedInput Proof.Verify.iv d) = none := by
  cases h : keyOf f (seedInput Proof.Verify.iv d) with
  | none => rfl
  | some κ =>
    obtain ⟨n, hk, _, he⟩ := keyOf_spec h
    have ht : slotTag (seedInput Proof.Verify.iv d) 0 = 0x31762f726968 := by
      rw [slotTag, seedInput, lane_ofFn _ _ (by decide)]
      rfl
    rw [he, nonceInput, slotTag_duplexOf _ _ (by decide)] at ht
    split at ht
    · rename_i hi
      have ht' := (validPending_key hk n).2 _ (List.getElem_mem hi)
      rcases ht' with h1 | h4
      · rw [h1] at ht; exact absurd ht (by decide)
      · rw [h4] at ht; exact absurd ht (by decide)
    · exact absurd ht (by decide)

theorem flush_not_nonce {sp : Sponge} (hs : ProverSp sp) (f : ℕ) :
    keyOf f (duplexInput sp) = none := by
  cases h : keyOf f (duplexInput sp) with
  | none => rfl
  | some κ =>
    obtain ⟨n, hk, _, he⟩ := keyOf_spec h
    have hv : ValidPending sp.pending := ⟨hs.1, fun e h ↦ Or.inl (hs.2 e h)⟩
    have hp := congrArg parsePending he
    rw [duplexInput_eq, parsePending_duplexOf _ hv, nonceInput,
      parsePending_duplexOf _ (validPending_key hk n)] at hp
    have h4 := hs.2 (nonceOf n, dsPowNonce) (by rw [hp]; simp)
    exact absurd (show 4 = 1 from h4) (by decide)

-- Conditional on a successful lookup, every trial at a full queue shares the same flush.
theorem full_queue {sp : Sponge} (h4 : sp.pending.length = 4)
    {F : KeccakState → Option KeccakState} {v : KeccakState} (hv : F (duplexInput sp) = some v)
    {n : ℕ} {r : UInt64 × Sponge} (h : absorbNonce F sp (nonceOf n) = some r) :
    F (nonceInput (capOf v) [] n) = some r.2.state ∧
    squeeze F r.2 = some (challengeOf r.2.state, ⟨r.2.state, [], none⟩) := by
  obtain ⟨sp',ha,u,hu,rfl⟩ := (absorbNonce_option _ _ _ _).mp h
  rw [absorb_option, ite_eq_left h4] at ha
  obtain ⟨v',hv',rfl⟩ := ha
  rw [hv] at hv'
  cases hv'
  rw [duplexInput_eq] at hu
  exact ⟨hu, squeeze_ground _ rfl⟩

theorem first_use {f : ℕ} (hf : f ≤ 2^64) {κ : PowKey} (hk : KeyOk κ)
    {l : Log} (h : κ ∉ keys f l) {n : ℕ} (hn : n < f) :
    lookF l (nonceInput κ.1 κ.2 n) = none := by
  by_contra he
  obtain ⟨v,hv⟩ := Option.ne_none_iff_exists'.mp he
  obtain ⟨_,hi,hei,_⟩ := (lookF_eq_some_iff _ _ v).mp hv
  exact h (List.mem_toFinset.mpr (List.mem_filterMap.mpr
    ⟨_,mem_fIns_of_getElem hi hei,keyOf_nonceInput hf hk hn⟩))

theorem winner_replay {bits f : ℕ} {κ : PowKey} {l : Log} (h : Solved bits f l κ) (more : Log) :
    powTerm bits f (l ++ more) κ = 0 := by
  obtain ⟨n,hn,d,hd,hp⟩ := h
  exact ite_eq_left (show Solved bits f (l ++ more) κ from
    ⟨n,hn,d,lookF_append_of_some hd _,hp⟩)

end MldsaGkr.Prover.Coins
