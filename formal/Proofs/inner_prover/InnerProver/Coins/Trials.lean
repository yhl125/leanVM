import InnerProver.Coins.Live

namespace MldsaGkr.Prover.Coins
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

-- The cached flush identifies a single base even though searchM retries from sp.
def Base (l : Log) (sp : Sponge) (κ : PowKey) : Prop :=
  if sp.pending.length = 4 then
    ∃ v, lookF l (duplexInput sp) = some v ∧ κ = (capOf v, [])
  else κ = (capOf sp.state, sp.pending)

def reply (u : KeccakState) : UInt64 × Sponge :=
  (Keccak.lane u 3, ⟨u, [], some (challengeOf u)⟩)

variable {α : Type} {l : Log} {sp : Sponge} {κ : PowKey} {n : ℕ}
  {b : ℝ≥0∞} {e : α → Prop} {k : UInt64 × Sponge → OracleComp KeccakCalls α}

-- Unfold Spec/Verifier/Transcript.absorbNonce before and after the pending-rate flush.
theorem nonce_bind (sp : Sponge) (n : ℕ)
    (k : UInt64 × Sponge → OracleComp KeccakCalls α) :
    (absorbNonce callKeccakF1600 sp (nonceOf n) >>= k) =
    if sp.pending.length = 4 then
      callKeccakF1600 (duplexInput sp) >>= fun v ↦
        callKeccakF1600 (nonceInput (capOf v) [] n) >>= fun u ↦ k (reply u)
    else
      callKeccakF1600 (nonceInput (capOf sp.state) sp.pending n) >>= fun u ↦ k (reply u) := by
  by_cases h : sp.pending.length = 4 <;>
    simp only [absorbNonce,Compile.absorb,duplex,rateScalars,h,↓reduceIte,bind_assoc,
      pure_bind,duplexInput_eq,nonceInput,reply]

theorem Base.append {x u : KeccakState} (h : Base l sp κ) :
    Base (l ++ [.inr (x,u)]) sp κ := by
  unfold Base at h ⊢
  split
  · rename_i h4
    rw [ite_eq_left h4] at h
    obtain ⟨v,hv,rfl⟩ := h
    exact ⟨v,lookF_append_of_some hv _,rfl⟩
  · rename_i h4
    rwa [ite_eq_right h4] at h

theorem Base.trial (h : Base l sp κ) :
    live (absorbNonce callKeccakF1600 sp (nonceOf n) >>= k) l e =
    live (callKeccakF1600 (nonceInput κ.1 κ.2 n) >>= fun u ↦ k (reply u)) l e := by
  rw [nonce_bind]
  unfold Base at h
  split at h
  · rename_i h4
    obtain ⟨v,hv,rfl⟩ := h
    rw [ite_eq_left h4, live_hit hv]
  · rename_i h4
    rw [ite_eq_right h4,h]

-- Only nonce indices from n onwards need to be absent, at the fixed position κ.
structure Scanning (sp : Sponge) (n : ℕ) (l : Log) (κ : PowKey) : Prop where
  base : Base l sp κ
  ok : KeyOk κ
  linked : Linked l
  mem : κ.1 ∈ seen l
  unused : ∀ m, n ≤ m → m < 2^64 → lookF l (nonceInput κ.1 κ.2 m) = none

theorem start_scan (hb : Base l sp κ) (hk : KeyOk κ) {v : KeccakState}
    (ho : Origin l v) (he : κ.1 = capOf v) (n : ℕ) : Scanning sp n l κ :=
  ⟨hb,hk,ho.linked,he.symm ▸ ho.mem,fun _ _ _ ↦ ho.unused (by rw [nonceInput,capOf_duplexOf,he])⟩

theorem Scanning.advance (h : Scanning sp n l κ) (hn : n < 2^64) (u : KeccakState)
    (hc : Clean (l ++ [.inr (nonceInput κ.1 κ.2 n,u)])) :
    Origin (l ++ [.inr (nonceInput κ.1 κ.2 n,u)]) u ∧
    Scanning sp (n+1) (l ++ [.inr (nonceInput κ.1 κ.2 n,u)]) κ := by
  have ho := next_origin h.linked (by rw [nonceInput,capOf_duplexOf]; exact h.mem) hc
  refine ⟨ho,h.base.append,h.ok,ho.linked,?_,fun m hm hm' ↦ ?_⟩
  · rw [seen_append]; exact List.mem_append_left _ h.mem
  · rw [lookF_append_inr_of_ne (fun he ↦ (Nat.ne_of_lt hm)
        (nonceInput_inj h.ok h.ok hm' hn he).2.symm)]
    exact h.unused _ (by omega) hm'

-- The actual first call supplies the flush. Reading it again is a cache hit.
theorem live_prepare (hs : ProverSp sp) (ho : Origin l sp.state)
    (step : ∀ l' κ', Scanning sp n l' κ' →
      live (absorbNonce callKeccakF1600 sp (nonceOf n) >>= k) l' e ≤ b) :
    live (absorbNonce callKeccakF1600 sp (nonceOf n) >>= k) l e ≤ b := by
  by_cases h4 : sp.pending.length = 4
  · have h := ho.unused (capOf_duplexInput sp)
    rw [nonce_bind,ite_eq_left h4]
    refine live_const h fun v hc ↦ ?_
    have hv := lookF_append_inr_self h v
    have ho' := next_origin ho.linked (by rw [capOf_duplexInput]; exact ho.mem) hc
    have hb : Base (l ++ [.inr (duplexInput sp,v)]) sp (capOf v,[]) :=
      by rw [Base,ite_eq_left h4]; exact ⟨v,hv,rfl⟩
    have bound := step _ _ (start_scan hb ⟨by simp,by simp⟩ ho' rfl n)
    rwa [nonce_bind,ite_eq_left h4,live_hit hv] at bound
  · exact step l (capOf sp.state,sp.pending)
      (start_scan (by rw [Base,ite_eq_right h4]) ⟨by dsimp; have := hs.1; omega, hs.2⟩ ho rfl n)

-- On a surviving prefix the first trial at n is new. The winning trial is replayed verbatim.
theorem live_trial (hn : n < 2^64)
    (start : (ProverSp sp ∧ Origin l sp.state) ∨ ∃ κ, Scanning sp n l κ)
    (w : KeccakState → ℝ≥0∞) (avg : (∑ u, w u) / Fintype.card KeccakState ≤ b)
    (step : ∀ l' u, Origin l' u → (∃ κ, Scanning sp (n+1) l' κ) →
      (∀ g : UInt64 × Sponge → OracleComp KeccakCalls α,
        live (absorbNonce callKeccakF1600 sp (nonceOf n) >>= g) l' e = live (g (reply u)) l' e) →
      live (k (reply u)) l' e ≤ w u) :
    live (absorbNonce callKeccakF1600 sp (nonceOf n) >>= k) l e ≤ b := by
  suffices ∀ l' κ', Scanning sp n l' κ' →
      live (absorbNonce callKeccakF1600 sp (nonceOf n) >>= k) l' e ≤ b by
    rcases start with ⟨hs,ho⟩ | ⟨κ,hκ⟩
    · exact live_prepare hs ho this
    · exact this _ _ hκ
  intro l' κ' h
  rw [h.base.trial]
  have hu := h.unused n le_rfl hn
  refine live_new hu w avg fun u hc ↦ ?_
  obtain ⟨ho,ha⟩ := h.advance hn u hc
  exact step _ u ho ⟨_,ha⟩ fun g ↦ by rw [ha.base.trial,live_hit (lookF_append_inr_self hu u)]

end MldsaGkr.Prover.Coins
