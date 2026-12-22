import InnerProver.Coins.Keys
import InnerProver.Coins.Tail

namespace MldsaGkr.Prover.Coins
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom OracleComp OracleSpec
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

-- Factor out the failure case of upstream Compile/Rom/Complete.lean
-- one_le_powPot_of_look. No verifier replay or assumption about honest messages is needed here.
theorem failed_potential {P : VerifierProgram Bool} {S : Strategy} {bits fuel : ℕ}
    (hfuel : fuel ≤ 2 ^ 64) (hfuel0 : fuel ≠ 0)
    (hg : ∀ h b k, P.after h = some (.grind b k) → S.Follows h → b ≤ bits)
    {ℓ : Log} {seed : KeccakState} (hr : proveM (lookH ℓ) (lookF ℓ) P S seed fuel = some none) :
    1 ≤ powPot bits fuel ℓ := by
  have hr' : proveFromM (lookH ℓ) (lookF ℓ) S fuel P ⟨seed, [], none⟩ [] [] = some none := hr
  obtain ⟨h', b', k, sp, ha, hfo, hsp, hf⟩ :=
    proveFromM_eq_some_none S fuel P ⟨seed, [], none⟩ [] [] (VerifierProgram.after.eq_1 P)
        ⟨by simp, by simp⟩ S.follows_nil hr'
  have hbB := hg h' b' k ha hfo
  have hall' := findNonceM_eq_some_none hf
  have hall : ∀ n < fuel, ∃ r, absorbNonce (lookF ℓ) sp (nonceOf n) = some r ∧
      passK bits r.2.state = false ∧ r.1 = Keccak.lane r.2.state 3 := fun n hn ↦ by
    obtain ⟨r, hr, hp⟩ := hall' n hn
    obtain ⟨-, -, u, -, hru, hsu, -⟩ := absorbNonce_option' hr
    refine ⟨r, hr, ?_, by rw [hru, hsu]⟩
    by_contra hB
    have := powOk_of_passK hbB (by simpa using hB)
    rw [hru] at hp
    rw [hsu, hp] at this
    cases this
  -- The position of the search, the same for every nonce.
  obtain ⟨κ, hκ, hnon⟩ : ∃ κ : PowKey, KeyOk κ ∧ ∀ n < fuel, ∃ u,
      lookF ℓ (nonceInput κ.1 κ.2 n) = some u ∧ passK bits u = false := by
    by_cases h4 : sp.pending.length = 4
    · obtain ⟨r0, hr0, -⟩ := hall 0 (Nat.pos_of_ne_zero hfuel0)
      obtain ⟨c0, ps0, u0, -, -, -, -, hif⟩ := absorbNonce_option' hr0
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨-, v, hv, -⟩ := hif
      refine ⟨(capOf v, []), ⟨by simp, by simp⟩, fun n hn ↦ ?_⟩
      obtain ⟨r, hr, hp, -⟩ := hall n hn
      obtain ⟨c, ps, u, hu, -, hsu, -, hif⟩ := absorbNonce_option' hr
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨rfl, v', hv', rfl⟩ := hif
      rw [hv] at hv'
      cases hv'
      exact ⟨u, hu, by rw [← hsu]; exact hp⟩
    · refine ⟨(capOf sp.state, sp.pending), ⟨by dsimp only; have := hsp.1; omega, hsp.2⟩,
        fun n hn ↦ ?_⟩
      obtain ⟨r, hr, hp, -⟩ := hall n hn
      obtain ⟨c, ps, u, hu, -, hsu, -, hif⟩ := absorbNonce_option' hr
      simp only [h4, ↓reduceIte] at hif
      obtain ⟨rfl, rfl⟩ := hif
      exact ⟨u, hu, by rw [← hsu]; exact hp⟩
  -- Its term is `1`.
  have hS : ¬ Solved bits fuel ℓ κ := by
    rintro ⟨n, hn, d, hd, hp⟩
    obtain ⟨d', hd', hp'⟩ := hnon n hn
    rw [hd'] at hd
    cases hd
    rw [hp'] at hp
    cases hp
  have hT : (tried fuel ℓ κ).card = fuel := by
    have : tried fuel ℓ κ = Finset.range fuel := by
      refine Finset.filter_true_of_mem fun n hn ↦ ?_
      obtain ⟨d, hd, -⟩ := hnon n (Finset.mem_range.mp hn)
      simp [hd]
    rw [this, Finset.card_range]
  have hterm : powTerm bits fuel ℓ κ = 1 := by
    simp [powTerm, hS, hT]
  have hmem : κ ∈ keys fuel ℓ := by
    obtain ⟨u, hu, -⟩ := hnon 0 (Nat.pos_of_ne_zero hfuel0)
    obtain ⟨i, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ u).mp hu
    exact List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_, mem_fIns_of_getElem hi hei,
      keyOf_nonceInput hfuel hκ (Nat.pos_of_ne_zero hfuel0)⟩)
  rw [← hterm]
  exact Finset.single_le_sum (fun _ _ ↦ bot_le) hmem

-- Keep exhaustion distinguishable from the empty byte string.
def attempt (d : Digest256) (P : VerifierProgram Bool) (S : Strategy) (f : ℕ) :
    OracleComp KeccakCalls (Option Bytes) := do
  let seed ← (Proof.Rom.innerSeed d).run callKeccak256 callKeccakF1600
  proveM callKeccak256 callKeccakF1600 P S seed f

theorem simulate_attempt (d : Digest256) (P : VerifierProgram Bool) (S : Strategy) (f : ℕ)
    (impl : QueryImpl KeccakCalls Option) :
    simulateQ impl (attempt d P S f) =
      (implF impl (seedInput Proof.Verify.iv d)).bind fun seed ↦
        proveM (implH impl) (implF impl) P S seed f := by
  simp only [attempt,simulateQ_bind,simulateQ_seedRun,simulateQ_proveM]
  rfl

theorem path_keys {P : VerifierProgram Bool} {ops : List Op} (ok : Fits (fun _ ↦ True) ops P)
    {S : Strategy} {d : Digest256} {f : ℕ} {z : Option Bytes × Log}
    (hz : z ∈ support ((simulateQ loggedRO (attempt d P S f)).run [])) :
    (keys f z.2).card ≤ ops.countP isWork := by
  have hr := (simulateQ_look_of_mem_support _ _ _ hz).2 _ (List.prefix_refl _)
  rw [simulate_attempt] at hr
  obtain ⟨seed,he,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨K,hk,hg⟩ := footprint ok S f (lookH z.2) (lookF z.2)
    ⟨seed,[],none⟩ ⟨by simp,by simp⟩ [] [] (r := z.1) hr
  refine (Finset.card_le_card (keys_subset (attempt d P S f) [] z hz ?_ ?_)).trans hk
  · simp [keys,fIns]
  have keeps : Keeps f K (lookF z.2) (implF (limited f K z.2)) := by
    intro t ht
    rw [implF, limited, ite_eq_left (show allowed f K (.inr t) from ht)]
    rfl
  have hh : implH (limited f K z.2) = lookH z.2 := by
    funext x
    rw [implH,limited,ite_eq_left (show allowed f K (.inl x) from trivial)]
    rfl
  rw [simulate_attempt,hh, keeps _ (by simp [seed_not_nonce]),
    show lookF z.2 (seedInput Proof.Verify.iv d) = some seed from he]
  exact hg _ keeps

theorem fuel_bound {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy) :
    let P := Verifier.program n (generated (depth n)) d
    Pr{let z ← (simulateQ KeccakCalls.randomOracle (attempt d P S (2^24))).run ∅}[z.1 = none] ≤
      ((3 + depth n / 4 : ℕ) : ℝ≥0∞) * missProb 17 ^ (2^24) := by
  intro P
  obtain ⟨hm,hc⟩ := program_bounds tag d
  obtain ⟨ops,ok,count⟩ := work_count tag d
  have hQ := isTotalQueryBound_bind (isTotalQueryBound_seedRun (Proof.Rom.innerSeed d))
    fun seed ↦ isTotalQueryBound_proveM hc S seed (2^24)
  rw [prEvent_run_randomOracle_eq_loggedRO _ (fun r _ ↦ r = none)]
  have h := prEvent_run_loggedRO_le_of_freshStepBound
    (reserve_step (b := 17) (f := 2^24) (by decide) (by decide) (3 + depth n / 4))
    (attempt d P S (2^24)) _ hQ [] (fun r _ ↦ r = none) fun z hz hev ↦ by
      have hk := (path_keys ok hz).trans count.le
      rw [reserve,ite_eq_left hk]
      have hr := (simulateQ_look_of_mem_support _ _ _ hz).2 _ (List.prefix_refl _)
      rw [simulate_attempt, hev] at hr
      obtain ⟨seed,_,hr⟩ := Option.bind_eq_some_iff.mp hr
      exact le_trans (failed_potential (P := P) (S := S) (seed := seed) (by decide) (by decide)
        (fun _ _ _ h _ ↦ (hm.after h).1) hr) le_self_add
  simpa [reserve,powPot_nil,keys,fIns] using h

end MldsaGkr.Prover.Coins
