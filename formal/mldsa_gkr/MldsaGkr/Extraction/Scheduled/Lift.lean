import MldsaGkr.Extraction.Scheduled.Rounds
import MldsaGkr.Extraction.Scheduled.Seed

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec Finset
open scoped ENNReal
attribute [local irreducible] instFintypeDigest instFintypeKState

theorem hitPast_of_not_noBadI (D : NearDecoder) {n : ℕ} (lo : 4 ≤ depth n) (hi : depth n ≤ 24) (hs : Checked (depth n) (generated (depth n))) {ℓ₀ ℓ : Log}
    (hf : ¬ Fail (Proof.Rom.innerSeeds n (depth n)) ℓ) (hpre : ℓ₀ <+: ℓ) {dg : Digest} {π : Proof} {d : NBDataI}
    (hd : nbDataI (depth n) dg π ℓ₀ = some d) {seed : KeccakState}
    (hseed : (Proof.Rom.innerSeed dg).run (lookH ℓ) (lookF ℓ) = some seed)
    {tr : WhirTrace} {s' : VerifierProgramState}
    (hrep : replayU (lookF ℓ) (innerProgramCut n dg) (startState π seed) = some ((true, tr), s'))
    (hnb : ¬ NoBadTrace D (codes (generated (depth n))) (wordsOfI ℓ₀ d.u) (innerKnown (depth n) d.u.known) tr 0) :
    HitPastG (GrindTargetHit (fun ℓ' i ↦ d.target (depth n) D (wordsOfI ℓ₀ d.u) ℓ' i)) ℓ₀.length ℓ := by
  classical
  have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := by
    obtain ⟨ℓ₁, rfl⟩ := hpre
    exact fun x v hx ↦ lookF_append_of_some hx ℓ₁
  unfold nbDataI at hd
  obtain ⟨seed₀, hseed₀, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hd
  let cfg := config (generated (depth n))
  have hss : seed₀ = seed := by
    obtain ⟨ℓ₁, rfl⟩ := hpre
    rw [innerSeed_run_append hseed₀ ℓ₁] at hseed
    exact Option.some.inj hseed
  subst hss
  dsimp only
  set s0 := startState π seed₀ with hs0
  -- The true replay, and the extractor's trace agreeing with it.
  obtain ⟨u', t', hu', -, ht', hagree⟩ := replayUpToI_cut hF lo hi hs hrep
  rw [hu] at hu'
  cases hu'
  rw [ht] at ht'
  cases ht'
  obtain ⟨g, r, hkn, hget, hbad⟩ := exists_roundBad D _ _ tr t 0 _ hagree hnb
  obtain ⟨hist, hfull, hdec⟩ := replayU_innerCut_split lo hi hs hrep
  have hdec' := hdec
  unfold WhirExt.decWhirCutS at hdec'
  obtain ⟨hlr, hrounds⟩ := decLevels_rounds _ 0 0 _ hdec'
  obtain ⟨q, hq, hdr⟩ := hrounds g r hget
  set D' : NBDataI := ⟨s0, u, t⟩ with hD'
  have hq' : (starts (depth n))[g]? = some q := hq
  obtain ⟨hopG, hopA, hopB⟩ := sk_opsI hq
  set off := mOff (depth n) with hoff
  have hHdrop : ∀ q', hist.drop (off + q') = (hist.drop (mOff (depth n))).drop q' := fun q' ↦ by
    simp only [List.drop_drop, hoff]
  have hdr' : decRound (hist.drop (off + q)) = some r := by rw [hHdrop]; exact hdr
  rw [decRound_eq_getElem] at hdr'
  obtain ⟨α₀, hα₀, hdr'⟩ := Option.bind_eq_some_iff.mp hdr'
  obtain ⟨β₀, hβ₀, hr⟩ := Option.map_eq_some_iff.mp hdr'
  subst hr
  simp only [List.getElem?_drop] at hα₀ hβ₀
  -- The steps of the round's proof of work and samples on the true replay.
  have hfull' : skelReplay (lookF ℓ) (skInner (depth n)) [] s0 = some (hist, s') := hfull
  set mA := off + q + 4 with hmA
  have hopA' : (skInner (depth n))[mA + 1]? = some .sample := by
    rw [show mA + 1 = mOff (depth n) + q + 5 by lia]; exact hopA
  have hopB' : (skInner (depth n))[mA + 2]? = some .sample := by
    rw [show mA + 2 = mOff (depth n) + q + 6 by lia]; exact hopB
  have hlenSK : mA + 2 < (skInner (depth n)).length := (List.getElem?_eq_some_iff.mp hopB').1
  obtain ⟨sA, hA⟩ := skelReplay_take_of hfull' (m := mA) (by lia)
  obtain ⟨rG, hstG, -, hA1⟩ := step_of_skelReplay hfull' hopG hA
  obtain ⟨tA, uA, nonce, rest, c, htA, huA, hts, hgr, hcA, hc1, hgA⟩ := opStep_grind hstG
  obtain ⟨rA, hstA, hHA, hA2⟩ := step_of_skelReplay hfull' hopA' hA1
  obtain ⟨hevA, hgA'⟩ := opStep_sample_ground hgA hstA
  obtain ⟨rB, hstB, hHB, -⟩ := step_of_skelReplay hfull' hopB' hA2
  obtain ⟨tB, uB, htB, huB, hevB⟩ := opStep_sample_fresh hgA' hstB
  have hαA : α₀ = challengeOf uA := by
    rw [show off + q + 5 = mA + 1 by lia, hHA, hevA] at hα₀
    exact (Option.some.inj hα₀).symm
  have hβB : β₀ = challengeOf uB := by
    rw [show off + q + 6 = mA + 2 by lia, hHB, hevB] at hβ₀
    exact (Option.some.inj hβ₀).symm
  -- Every proof of work passes on the true replay.
  obtain ⟨replayHist, hafter, hsk⟩ := skelReplay_of_replayU (lookF ℓ) _ s0 [] hrep
  have hfits := (skel_innerCut n lo hi hs dg).1 [] _ _ hafter
  have hsk' := hsk _ hfits
  have hPow := powOk_of_replayU _ s0 [] replayHist _ hrep hfits hsk'
  have hpowA : powOk (opBits (.grind Whir.foldGrindingBits)) (Keccak.lane uA 2) = true := by
    rw [← hc1]
    exact grindPass_of_powOk hPow hA hopG nonce rest c hts hgr hcA
  -- The rounds before `g`, read off a prefix of the history.
  have hroundsEq : ∀ m, off + q ≤ m →
      (traceRounds tr).take g = NBDataI.rounds (depth n) (hist.take m) g := fun m hm ↦ by
    refine List.ext_getElem? fun n' ↦ ?_
    simp only [NBDataI.rounds, List.getElem?_take, List.getElem?_map]
    split_ifs with hn'
    · have hn'R : n' < (traceRounds tr).length := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        lia
      rw [List.getElem?_eq_getElem hn'R]
      obtain ⟨q', hq'', hdr''⟩ := hrounds n' _ (List.getElem?_eq_getElem hn'R)
      have hsep := roundStarts_sep _ 0 0 cfg n' g q' q hq'' hq hn'
      have hq''' : (starts (depth n))[n']? = some q' := hq''
      rw [hq''', Option.map_some, decRound_take (by lia), hHdrop, hdr'']
      rfl
    · rfl
  have hbadT : RoundBad D (codes (generated (depth n))) (wordsOfI ℓ₀ u) t 0 g
      (NBDataI.rounds (depth n) (hist.take mA) g) (challengeOf uA) (challengeOf uB) := by
    rw [← hroundsEq mA (by lia), ← roundBad_take, ← hαA, ← hβB]
    exact hbad
  -- The chain starts at the seed's answer.
  obtain ⟨i₀, hout⟩ : ∃ i₀, OutAt ℓ i₀ s0.sponge.state := by
    rw [innerSeed_run_option] at hseed
    obtain ⟨i₀, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ seed₀).mp hseed
    exact ⟨i₀, hi, _, hei⟩
  -- The target of the round's proof of work, and of its `β`.
  have hα : ∀ xm, xm ∈ skelIn (lookF ℓ) ((skInner (depth n)).take mA) [] s0 ++
      opPreIn (.grind Whir.foldGrindingBits) sA ++ [tA] → lookF ℓ₀ xm = none →
      HitPastG (GrindTargetHit (fun ℓ' i ↦ D'.target (depth n) D (wordsOfI ℓ₀ u) ℓ' i)) ℓ₀.length ℓ :=
    fun xm hxm hmiss ↦ hitPast_of_skTarget hf hpre hfull' hout hopG hA htA huA hxm hmiss
      (D'.badA (depth n) D (wordsOfI ℓ₀ u) g) hpowA
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hbadT⟩)
      _ (g, false) fun ℓ' _ ↦ by
        simp only [NBDataI.target, show D'.kn (depth n) ≤ g from hkn, ↓reduceIte, hq', Option.bind_some]
        rfl
  have hopB'' : (skInner (depth n))[mA + 1 + 1]? = some .sample := hopB'
  have hβ : g = D'.kn (depth n) → ∀ xm, xm ∈ skelIn (lookF ℓ) ((skInner (depth n)).take (mA + 1 + 1)) [] s0 ++
      opPreIn .sample rA.2 ++ [tB] → lookF ℓ₀ xm = none →
      HitPastG (GrindTargetHit (fun ℓ' i ↦ D'.target (depth n) D (wordsOfI ℓ₀ u) ℓ' i)) ℓ₀.length ℓ := by
    intro hgk xm hxm hmiss
    obtain ⟨s₂, hT2⟩ := skelReplay_take_of hfull' (m := mA + 1 + 1) (by lia)
    rw [hA2] at hT2
    have hh₂ := (Prod.mk.inj (Option.some.inj hT2)).1
    have hbadB : RoundBad D (codes (generated (depth n))) (wordsOfI ℓ₀ u) t 0 g
        (NBDataI.rounds (depth n) (hist.take (mA + 1 + 1)) g)
        (alphaAt (hist.take (mA + 1 + 1)) (mOff (depth n) + q + 5)) (challengeOf uB) := by
      have hal : alphaAt (hist.take (mA + 1 + 1)) (mOff (depth n) + q + 5) = α₀ := by
        have hlt5 : mOff (depth n) + q + 5 < mA + 1 + 1 := by lia
        rw [alphaAt, List.getElem?_take]
        simp only [hlt5, ↓reduceIte]
        rw [show mOff (depth n) + q + 5 = mA + 1 by lia, hHA, hevA, hαA]
        rfl
      rw [hal, ← hroundsEq (mA + 1 + 1) (by lia), ← roundBad_take, ← hβB]
      exact hbad
    refine hitPast_of_skTarget hf hpre hfull' hout hopB'' hA2 htB huB hxm hmiss
      (D'.badB (depth n) D (wordsOfI ℓ₀ u) g q) (by simp [opBits, powOk, Nat.mod_one]) ?_ _ (g, true) fun ℓ' _ ↦ ?_
    · rw [hh₂]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadB⟩
    · simp only [NBDataI.target, hgk, ↓reduceIte]
      rw [← hgk, hq', Option.bind_some, show mOff (depth n) + q + 6 = mA + 1 + 1 by lia]
  -- Where the replay over `ℓ₀` stops.
  obtain ⟨k, hk, _, hk1, hk2⟩ := replayUpToI_spec hF hfull
  rw [hu] at hk
  have hkk : u.known = k := by rw [Option.some.inj hk]
  have hknv : innerKnown (depth n) u.known = levelsKnown (16+(depth n)) 0 0 cfg (k - off) := by
    simp only [innerKnown, cfg, hkk, hoff]
  have hkbound : k < off + q + 7 := by
    by_contra hcon
    push Not at hcon
    have := (lt_levelsKnown_iff _ 0 0 cfg (k - off) g q hq).mpr (by lia)
    rw [← hknv] at this
    have hkn' : innerKnown (depth n) u.known ≤ g := hkn
    lia
  by_cases done : (skelReplayUpTo (lookF ℓ₀) (skInner (depth n)) [] s0).2.1 = []
  · exfalso
    have hknown := decInner_known hdec
    have hlen := (List.getElem?_eq_some_iff.mp hget).1
    rw [← hk2 done, ← hkk] at hknown
    exact (Nat.not_le_of_lt hlen) (hknown.trans hkn)
  obtain ⟨op₀, _, hop₀⟩ := List.exists_cons_of_ne_nil done
  obtain ⟨xm, hxm, hmiss⟩ := skelReplayUpTo_missing hF hfull hop₀
  obtain ⟨hopst, hdone⟩ := stuck_get hop₀
  rw [← hk1] at hopst hdone
  have hpre₂ := skelReplay_mono hF hdone
  rcases lt_trichotomy (k) mA with hlt | heq | hgt
  · exact hα xm (List.mem_append_left _ (List.mem_append_left _
      (opIn_subset_skelIn_take hpre₂ hopst hlt hxm))) hmiss
  · rw [heq] at hpre₂ hopst
    rw [hopG] at hopst
    obtain rfl := (Option.some.inj hopst).symm
    rw [hA] at hpre₂
    obtain rfl := (Prod.mk.inj (Option.some.inj hpre₂)).2
    rw [opIn_eq_of_chalIn htA] at hxm
    rcases List.mem_append.mp hxm with h | h
    · exact hα xm (List.mem_append_left _ (List.mem_append_right _ h)) hmiss
    · exact hα xm (List.mem_append_right _ h) hmiss
  · rcases (show k = mA + 1 ∨ k = mA + 1 + 1 by lia)
      with h1 | h2
    · exfalso
      rw [h1] at hpre₂ hopst
      rw [hopA'] at hopst
      obtain rfl := (Option.some.inj hopst).symm
      rw [hA1] at hpre₂
      have hs22 := (Prod.mk.inj (Option.some.inj hpre₂)).2
      have hstuck := skelReplayUpTo_stuck (lookF ℓ₀) (skInner (depth n)) [] s0 hop₀
      rw [← hs22] at hstuck
      exact opStep_sample_ground_some hgA hstuck
    · have hgk : g = D'.kn (depth n) := by
        refine le_antisymm ?_ hkn
        rcases Nat.eq_zero_or_pos g with hg0 | hgpos
        · lia
        have hgR : g - 1 < (starts (depth n)).length := by
          have := (List.getElem?_eq_some_iff.mp hq').1
          lia
        obtain ⟨q', hq''⟩ : ∃ q', (starts (depth n))[g - 1]? = some q' :=
          ⟨_, List.getElem?_eq_getElem hgR⟩
        have hsep := roundStarts_sep _ 0 0 cfg (g - 1) g q' q hq'' hq (by lia)
        have := (lt_levelsKnown_iff _ 0 0 cfg (k - off) (g - 1) q' hq'').mpr
          (by lia)
        rw [← hknv] at this
        show g ≤ innerKnown (depth n) u.known
        lia
      rw [h2] at hpre₂ hopst
      rw [hopB''] at hopst
      obtain rfl := (Option.some.inj hopst).symm
      rw [hA2] at hpre₂
      rw [← (Prod.mk.inj (Option.some.inj hpre₂)).2, opIn_eq_of_chalIn htB] at hxm
      exact hβ hgk xm (List.mem_append_right _ (by simpa [opPreIn] using hxm)) hmiss

end MldsaGkr.Extraction.Scheduled
