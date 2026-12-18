/- Adapted from leanVM, Protocol/EndToEnd/Sound/NoBadProb.lean (MIT / Apache-2.0). -/
import MldsaGkr.Security128.Outer.Extractor
import LeanVM.Protocol.EndToEnd.Sound.NoBadProb

/-! Keep the stock prefix, trace and target indices. Each target and its weight use the
    same modified codes as the descent, including the case of a missing seed. -/
namespace MldsaGkr.Security128.Outer

open LeanVM LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
  LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.Whir
  LeanVM.Protocol.Whir.Sound LeanVM.Protocol.KeccakHash
  LeanVM.Protocol.Rom
open OracleComp OracleSpec Finset
open scoped ENNReal

/- The enumerations of `Digest256` and `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

set_option maxHeartbeats 3000000
section
variable (d : NBData)

/-- The levels' codes. -/
def targetCodes : ℕ → LevelCode := codesOf d.u.sizes.1.stackLog d.u.sizes.2

variable (D : ExactDecoder) (cs : List (ℕ × ℕ × Word))

open Classical in
/-- **Round `g`'s bad challenges**, the rounds before it read off a history. -/
noncomputable def badAlpha (g : ℕ) (h : List Ev) : Finset E :=
  univ.filter fun α ↦ RoundBad D (targetCodes d) cs d.t 0 g (d.rounds h g) α

/-- **The targets**: round `g`'s challenge, from the first unknown round on, on the replay from the
start state the log gives. -/
noncomputable def roundTarget (ℓ : Log) (g : ℕ) : Option GrindTarget :=
  if d.kn ≤ g then d.starts[g]?.bind fun q ↦ (d.start ℓ).bind fun s0 ↦
    skTarget (lookF ℓ) d.sk [] s0 (d.off + q + 2) (badAlpha d D cs g) else none

/-- Round `g`'s list bound. -/
def roundLimit (g : ℕ) : ℕ := roundCap (fun i _ ↦ ((targetCodes d) i).listMax) d.t 0 g

/-- **The targets' weights**: `2^-192` a tuple of the round's list. -/
noncomputable def roundWeight (g : ℕ) : ℝ≥0∞ :=
  if d.kn ≤ g then (roundLimit d g : ℝ≥0∞) * 2⁻¹ ^ 192 else 0

end
/-- **The facts of the data**: the ladder is admissible, as long as the levels' certificates, the
trace has its shape, a start for every round. -/
theorem nbData_shape {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    Whir.Admissible d.u.sizes.1.stackLog d.u.sizes.2 ∧
      d.config.length = (certsOf d.u.sizes.1.stackLog d.u.sizes.2).length ∧
      TraceShape (targetCodes d) d.config.length d.t 0 ∧
      (traceRounds d.t).length = d.starts.length := by
  unfold nbData at hd
  obtain ⟨u, -, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  have hadm := admissible_of_ladder hc
  obtain ⟨cfg, c, rest, hc', hl, hch, -⟩ := shapeOK_facts (shapeOK_of_admissible hadm)
  rw [hc] at hc'
  cases hc'
  obtain ⟨level, crest, F⟩ := level0Facts (shapeOK_of_admissible hadm)
  have hcfg := F.hc
  rw [hc] at hcfg
  cases hcfg
  unfold decBody decWhirCut at ht
  rw [hc, Option.bind_some] at ht
  refine ⟨hadm, by rw [hl, (chain_levelFacts _ _ _ hch).1], ?_, (decLevels_rounds _ 0 0 _ ht).1⟩
  have := decLevels_shape _ 0 0 _ ht F.hA
  rwa [Nat.zero_add] at this

/-! ## The targets' weights -/

/-- **The targets' weights are at most the lift's error.** -/
theorem sum_weight_le {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) :
    ∑ g ∈ range d.starts.length, roundWeight d g ≤ liftError := by
  obtain ⟨hadm, hlen, hsh, hR⟩ := nbData_shape hd
  calc ∑ g ∈ range d.starts.length, roundWeight d g
      ≤ ∑ g ∈ range d.starts.length, (roundLimit d g : ℝ≥0∞) * 2⁻¹ ^ 192 := sum_le_sum fun g _ ↦ by
        unfold roundWeight
        split_ifs
        · exact le_rfl
        · exact zero_le
    _ = ((∑ g ∈ range d.starts.length, roundLimit d g : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 192 := by
        rw [Nat.cast_sum, sum_mul]
    _ ≤ ((2 ^ 19 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 192 := by
        gcongr
        rw [← hR]
        unfold roundLimit
        rw [sum_roundCap _ d.t 0 hsh, Nat.sub_zero, hlen]
        simp only [Nat.zero_add, targetCodes]
        rw [← roundListSum_eq]
        exact roundListSum_le hadm
    _ = liftError := rfl

variable {X : Type} {σ : Seeds X} {ℓ : Log}

/-- **A bad lifted round hits a target**: without failure, on the data `d` of the prefix `ℓ₀`,
where the true replay of the cut verifier over the log `ℓ` returns its trace and the trace has a
bad lifted round, a permutation entry past `ℓ₀` hits a target of `d`. Where `ℓ₀` gives the seed,
the replay over `ℓ₀` stops at an input missing from it, at or before the round's challenge
(`replayUpToS_spec`); where it does not, the seed's answer is past `ℓ₀` (`seed_fresh`) and every
challenge after it is fresh. -/
theorem hitPast_of_not_noBad (D : ExactDecoder) (hf : ¬ Fail σ ℓ) {ℓ₀ : Log} (hpre : ℓ₀ <+: ℓ)
    {bc : List K} {pd : Digest256} {π : Proof} {d : NBData} (hd : nbData bc pd π ℓ₀ = some d)
    {seed : KeccakState} (hseed : (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed)
    {a : Verifier.Layout × ℕ} {tr : WhirTrace} {s' : VerifierProgramState}
    (hrep : replayU (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed) =
      some ((true, (a, tr)), s'))
    (hnb : ¬ NoBadTrace D (codesOf a.1.stackLog a.2) (wordsOf ℓ₀ d.u) d.u.knownRounds tr 0) :
    HitPastG (GrindTargetHit (fun ℓ' g ↦ roundTarget d D (wordsOf ℓ₀ d.u) ℓ' g)) ℓ₀.length ℓ := by
  classical
  have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := by
    obtain ⟨ℓ₁, rfl⟩ := hpre
    exact fun x v hx ↦ lookF_append_of_some hx ℓ₁
  -- The data.
  unfold nbData at hd
  obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨config, hc, rfl⟩ := Option.map_eq_some_iff.mp hd
  set s0 := startState π seed with hs0
  -- The extractor's trace agrees with the true one in its known rounds.
  obtain ⟨u', t', hu', hsz, -, ht', hagree⟩ := extractorReplay_cut hpre hseed hrep
  rw [hu] at hu'
  cases hu'
  subst hsz
  rw [ht] at ht'
  cases ht'
  obtain ⟨g, r, hkn, hget, hbad⟩ := exists_roundBad D _ _ tr t 0 _ hagree hnb
  obtain ⟨hs, s₁, hb, h₁, ha, h₂, hdec⟩ := replayU_cut_split hrep
  have hctx : ctxAfter [] hs = [] := ctxAfter_skelReplay_reads _ _ _ _ h₁
  have hfull : skelReplay (lookF ℓ) (skSizes ++ skBody u.sizes.1 u.sizes.2) [] s0 =
      some (hs ++ hb, s') := by
    rw [skelReplay_append, h₁, Option.bind_some, hctx, h₂, Option.map_some]
  have hls : hs.length = skSizes.length := length_skelReplay _ _ _ _ h₁
  -- The round's start and its challenge in the history.
  have hdec' := hdec
  unfold decBody decWhirCut at hdec'
  rw [hc, Option.bind_some] at hdec'
  obtain ⟨hlr, hrounds⟩ := decLevels_rounds _ 0 0 _ hdec'
  obtain ⟨q, hq, hdr⟩ := hrounds g r hget
  set D' : NBData := ⟨startOn bc pd π, u, t, config⟩ with hD'
  have hq' : D'.starts[g]? = some q := hq
  obtain ⟨hopR, hopA⟩ := sk_ops (d := D') hc rfl hq'
  set off := D'.off with hoff
  have hoff' : off = hs.length + (skBodyHead u.sizes.1 u.sizes.2).length := by
    rw [hoff, NBData.off, hls]
  have hHdrop : ∀ q', (hs ++ hb).drop (off + q') =
      (hb.drop (skBodyHead u.sizes.1 u.sizes.2).length).drop q' := fun q' ↦ by
    rw [hoff', Nat.add_assoc, ← List.drop_drop, List.drop_left]
    simp only [List.drop_drop]
  have hdr' : decRound ((hs ++ hb).drop (off + q)) = some r := by rw [hHdrop]; exact hdr
  unfold decRound at hdr'
  simp only [List.getElem?_drop] at hdr'
  -- The round's last read and its challenge on the true replay.
  have hfull' : skelReplay (lookF ℓ) D'.sk [] s0 = some (hs ++ hb, s') := hfull
  set mA := off + q + 2 with hmA
  have hlenSK : mA < D'.sk.length := (List.getElem?_eq_some_iff.mp hopA).1
  obtain ⟨sR, hR1⟩ := skelReplay_take_of hfull' (m := off + q + 1) (by omega)
  obtain ⟨rR, hstR, -, hR2⟩ := step_of_skelReplay hfull' hopR hR1
  obtain ⟨sA, hA⟩ := skelReplay_take_of hfull' (m := mA) (by omega)
  have hsA : sA = rR.2 := by
    rw [show off + q + 1 + 1 = mA by omega, hA] at hR2
    exact (Prod.mk.inj (Option.some.inj hR2)).2
  have hgA : sA.sponge.ground = none := by rw [hsA]; exact opStep_read_ground hstR
  obtain ⟨rA, hstA, hHA, -⟩ := step_of_skelReplay hfull' hopA hA
  obtain ⟨tA, uA, htA, huA, hevA⟩ := opStep_sample_fresh hgA hstA
  have hαA : r = challengeOf uA := by
    rw [hHA, hevA] at hdr'
    exact (Option.some.inj hdr').symm
  -- The rounds before `g`, read off a prefix of the history.
  have hroundsEq : ∀ m, off + q ≤ m →
      (traceRounds tr).take g = D'.rounds ((hs ++ hb).take m) g := fun m hm ↦ by
    refine List.ext_getElem? fun n' ↦ ?_
    simp only [NBData.rounds, List.getElem?_take, List.getElem?_map]
    split_ifs with hn'
    · have hn'R : n' < (traceRounds tr).length := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        omega
      rw [List.getElem?_eq_getElem hn'R]
      obtain ⟨q', hq'', hdr''⟩ := hrounds n' _ (List.getElem?_eq_getElem hn'R)
      have hsep := roundStarts_sep _ 0 0 config n' g q' q hq'' hq hn'
      have hq''' : D'.starts[n']? = some q' := hq''
      rw [hq''', Option.map_some, decRound_take (by omega), hHdrop, hdr'']
      rfl
    · rfl
  have hbadT : RoundBad D (targetCodes D') (wordsOf ℓ₀ u) t 0 g
      (D'.rounds ((hs ++ hb).take mA) g) (challengeOf uA) := by
    rw [← hroundsEq mA (by omega), ← roundBad_take, ← hαA]
    exact hbad
  -- Where the replay starts.
  obtain ⟨i₀, hout, hstart, hfr⟩ := start_facts (π := π) hf hpre hseed
  -- The round's challenge is a hit where it is drawn past `ℓ₀`.
  have hα : (ℓ₀.length ≤ i₀ ∨ ∃ xm ∈ skelIn (lookF ℓ) (D'.sk.take mA) [] s0 ++
      opPreIn .sample sA ++ [tA], lookF ℓ₀ xm = none) →
      HitPastG (GrindTargetHit (fun ℓ' g ↦ roundTarget D' D (wordsOf ℓ₀ u) ℓ' g)) ℓ₀.length ℓ :=
    fun hfresh ↦ hitPast_of_skTarget hf hpre hfull' hout hopA hA htA huA hfresh
      (badAlpha D' D (wordsOf ℓ₀ u) g) (by simp [opBits, powOk, Nat.mod_one])
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadT⟩) _ g fun ℓ' h1 h2 h3 ↦ by
        simp only [roundTarget, show D'.kn ≤ g from hkn, ↓reduceIte, hq', Option.bind_some]
        rw [show D'.start ℓ' = some s0 from hstart ℓ' h1 h2 h3, Option.bind_some]
  rcases hfr with hseed₀ | hfr
  swap
  · exact hα (Or.inl hfr)
  -- `ℓ₀` gives the seed: where the replay over `ℓ₀` stops.
  have hu₀ : replayUpToS (lookF ℓ₀) bc s0 = some u := by
    simpa only [extractorReplay, hseed₀] using hu
  obtain ⟨k, hk, -, hns, hst0⟩ := replayUpToS_spec hF h₁ ha h₂
  rw [hu₀] at hk
  have hkk : u.known = k := by rw [Option.some.inj hk]
  set headLen := (skBodyHead u.sizes.1 u.sizes.2).length with hhead
  have hknv : u.knownRounds = levelsKnown u.sizes.1.stackLog 0 0 config (k - headLen) := by
    simp only [UpTo.knownRounds, bodyKnown, hc, hkk]
    rfl
  have hkbound : k < headLen + q + 3 := by
    by_contra hcon
    push Not at hcon
    have := (lt_levelsKnown_iff _ 0 0 config (k - headLen) g q hq).mpr (by omega)
    rw [← hknv] at this
    have hkn' : u.knownRounds ≤ g := hkn
    omega
  have hoffv : off = skSizes.length + headLen := by rw [hoff', hls]
  have hSKtake : ∀ j, D'.sk.take (skSizes.length + j) =
      skSizes ++ (skBody u.sizes.1 u.sizes.2).take j := fun j ↦ by
    rw [NBData.sk, List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
  by_cases hs1 : (skelReplayUpTo (lookF ℓ₀) skSizes [] s0).2.1 = []
  · obtain ⟨hk1, hk2⟩ := hns hs1
    by_cases hs2 : (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).2.1 = []
    · exfalso
      have hkb := hk2 hs2
      have hkn' := decBody_known hdec
      have h1 : (traceRounds tr).length ≤ u.knownRounds := by
        rw [UpTo.knownRounds, hkk, hkb]
        exact hkn'
      have h2 := (List.getElem?_eq_some_iff.mp hget).1
      have hkn'' : u.knownRounds ≤ g := hkn
      omega
    obtain ⟨op₀, rest₀, hop₀⟩ := List.exists_cons_of_ne_nil hs2
    obtain ⟨xm, hxm, hmiss⟩ := skelReplayUpTo_missing hF h₂ hop₀
    obtain ⟨hget₂, hdone₂⟩ := stuck_get hop₀
    rw [← hk1] at hget₂ hdone₂
    have hctx₂ : ctxAfter [] (hs ++ (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).1)
        = ctxAfter [] (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).1 := by
      unfold ctxAfter at hctx ⊢
      rw [List.foldl_append, hctx]
    have hpre₂ : skelReplay (lookF ℓ) (D'.sk.take (skSizes.length + k)) [] s0 =
        some (hs ++ (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).1,
          (skelReplayUpTo (lookF ℓ₀) (skBody u.sizes.1 u.sizes.2) [] s₁).2.2) := by
      rw [hSKtake, skelReplay_append, h₁, Option.bind_some, hctx, skelReplay_mono hF hdone₂,
        Option.map_some]
    have hopst : D'.sk[skSizes.length + k]? = some op₀ := by
      simp only [NBData.sk]
      rw [getElem?_append_add]
      exact hget₂
    rw [← hctx₂] at hxm
    rcases Nat.lt_or_ge (skSizes.length + k) mA with hlt | hge
    · exact hα (Or.inr ⟨xm, List.mem_append_left _ (List.mem_append_left _
        (opIn_subset_skelIn_take hpre₂ hopst hlt hxm)), hmiss⟩)
    · have heq : skSizes.length + k = mA := by omega
      rw [heq] at hpre₂ hopst
      rw [hopA] at hopst
      obtain rfl := (Option.some.inj hopst).symm
      rw [hA] at hpre₂
      obtain rfl := (Prod.mk.inj (Option.some.inj hpre₂)).2
      rw [opIn_eq_of_chalIn htA] at hxm
      rcases List.mem_append.mp hxm with h | h
      · exact hα (Or.inr ⟨xm, List.mem_append_left _ (List.mem_append_right _ h), hmiss⟩)
      · exact hα (Or.inr ⟨xm, List.mem_append_right _ h, hmiss⟩)
  · obtain ⟨op₀, rest₀, hop₀⟩ := List.exists_cons_of_ne_nil hs1
    obtain ⟨xm, hxm, hmiss⟩ := skelReplayUpTo_missing hF h₁ hop₀
    obtain ⟨hget₀, hdone₀⟩ := stuck_get hop₀
    have hstlt := (List.getElem?_eq_some_iff.mp hget₀).1
    have hpre₀ : skelReplay (lookF ℓ) (D'.sk.take (skelReplayUpTo (lookF ℓ₀) skSizes [] s0).1.length)
        [] s0 = some ((skelReplayUpTo (lookF ℓ₀) skSizes [] s0).1,
          (skelReplayUpTo (lookF ℓ₀) skSizes [] s0).2.2) := by
      simp only [NBData.sk]
      rw [List.take_append_of_le_length hstlt.le]
      exact skelReplay_mono hF hdone₀
    have hop₀' : D'.sk[(skelReplayUpTo (lookF ℓ₀) skSizes [] s0).1.length]? = some op₀ := by
      simp only [NBData.sk]
      rw [List.getElem?_append_left hstlt]
      exact hget₀
    exact hα (Or.inr ⟨xm, List.mem_append_left _ (List.mem_append_left _
      (opIn_subset_skelIn_take hpre₀ hop₀' (by omega) hxm)), hmiss⟩)

/-- **The bad sets are at most the rounds' lists.** -/
theorem card_bad_le {bc : List K} {pd : Digest256} {π : Proof} {ℓ₀ : Log} {d : NBData}
    (hd : nbData bc pd π ℓ₀ = some d) (D : ExactDecoder) (cs : List (ℕ × ℕ × Word)) (g : ℕ)
    (h : List Ev) : (badAlpha d D cs g h).card ≤ roundLimit d g := by
  obtain ⟨hadm, -, hsh, -⟩ := nbData_shape hd
  exact card_roundBadA_le (capL := fun i _ ↦ ((targetCodes d) i).listMax)
    (fun i j m Q _ hj ↦ card_tlist_round_le hadm (by omega) Q) d.t 0 g _ hsh

/-- The targets of the logged experiment's adversary output `p`. -/
noncomputable def nbTargets {α : Type} (D : ExactDecoder) (bc : α → List K) (pd : α → Digest256)
    (π : α → Proof) (p : α × Log) (ℓ : Log) (g : ℕ) : Option GrindTarget :=
  (nbData (bc p.1) (pd p.1) (π p.1) p.2).bind fun d ↦ roundTarget d D (wordsOf p.2 d.u) ℓ g

/-- Their weights. -/
noncomputable def nbWeights {α : Type} (bc : α → List K) (pd : α → Digest256) (π : α → Proof)
    (p : α × Log) (g : ℕ) : ℝ≥0∞ :=
  match nbData (bc p.1) (pd p.1) (π p.1) p.2 with
  | some d => roundWeight d g
  | none => 0

/-- **A lifted round is bad with probability at most `liftError`**: in the logged experiment,
the probability that the verifier's log does not extend the adversary's, or that, without
failure, a lifted round of the true trace is bad, is at most `liftError`. Where the adversary's
answers do not give the seed, every round is lifted. -/
theorem prEvent_logged2_noBadOK_le {α : Type} (A : OracleComp KeccakCalls α)
    (V : α → OracleComp KeccakCalls Bool) (QV : ℕ) (hV : ∀ a, IsTotalQueryBound (V a) QV)
    (D : ExactDecoder) (bc : α → List K) (pd : α → Digest256) (π : α → Proof) :
    Pr{let w ← logged2 A V}[¬ w.1.2 <+: w.2.2 ∨
      (¬ Fail leanVmSeeds w.2.2 ∧ ¬ NoBadOK D (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 w.2.2)] ≤
      liftError := by
  classical
  have hT : ∀ p ℓ e g t, p.2 <+: ℓ → nbTargets D bc pd π p ℓ g = some t →
      nbTargets D bc pd π p (ℓ ++ [e]) g = some t := by
    intro p ℓ e g t _ h
    unfold nbTargets at h ⊢
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hd, Option.bind_some]
    obtain ⟨-, -, hst⟩ := nbData_spec hd
    simp only [roundTarget] at h ⊢
    split_ifs at h ⊢
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s0, hs0, h⟩ := Option.bind_eq_some_iff.mp h
    rw [hq, Option.bind_some]
    have hs0' : d.start (ℓ ++ [e]) = some s0 := by
      rw [hst] at hs0 ⊢
      unfold startOn at hs0 ⊢
      obtain ⟨seed, hseed, rfl⟩ := Option.map_eq_some_iff.mp hs0
      rw [seed_run_append hseed, Option.map_some]
    rw [hs0', Option.bind_some]
    exact skTarget_mono (fun x v hx ↦ lookF_append_of_some hx _) h
  have hJ : ∀ p ℓ g t, p.2 <+: ℓ → nbTargets D bc pd π p ℓ g = some t →
      g ∈ nbIndices bc pd π p := by
    intro p ℓ g t _ h
    unfold nbTargets at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbIndices, hd]
    simp only [roundTarget] at h
    split_ifs at h
    obtain ⟨q, hq, -⟩ := Option.bind_eq_some_iff.mp h
    exact mem_range.mpr (List.getElem?_eq_some_iff.mp hq).1
  have hε : ∀ p ℓ g t, p.2 <+: ℓ → nbTargets D bc pd π p ℓ g = some t →
      2⁻¹ ^ min t.bits 64 * t.bad.card * 2⁻¹ ^ 192 ≤ nbWeights bc pd π p g := by
    intro p ℓ g t _ h
    unfold nbTargets at h
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [nbWeights, hd]
    obtain ⟨-, hc, -⟩ := nbData_spec hd
    simp only [roundTarget] at h
    split_ifs at h with hk
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s0, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨-, hopA⟩ := sk_ops hc rfl hq
    unfold skTarget at h
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨op, hop, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t', -, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hopA] at hop
    obtain rfl := Option.some.inj hop
    simp only [roundWeight, hk, ↓reduceIte, opBits, Nat.zero_min, pow_zero, one_mul]
    gcongr
    exact_mod_cast card_bad_le hd D (wordsOf p.2 d.u) g r.1
  have hB : ∀ p, ∑ g ∈ nbIndices bc pd π p, nbWeights bc pd π p g ≤ liftError := by
    intro p
    rcases hd : nbData (bc p.1) (pd p.1) (π p.1) p.2 with _ | d
    · simp [nbIndices, hd]
    · simp only [nbIndices, nbWeights, hd]
      exact sum_weight_le hd
  refine (prEvent_mono_of_support _ _ _ fun w _ h ↦ ?_).trans
    (prEvent_logged2_grindTargetsOn_le A V QV hV (nbIndices bc pd π) (nbTargets D bc pd π) hT hJ
      (nbWeights bc pd π) hε liftError hB)
  rcases h with h | ⟨hf, hnb⟩
  · exact Or.inl h
  by_cases hpre : w.1.2 <+: w.2.2
  swap
  · exact Or.inl hpre
  right
  simp only [NoBadOK, not_forall] at hnb
  obtain ⟨u, seed, a, tr, s', hx, hseed, hrep, hnb⟩ := hnb
  obtain ⟨u', t, hu', hsz, -, ht, -⟩ := extractorReplay_cut hpre hseed hrep
  rw [hx] at hu'
  cases hu'
  subst hsz
  have ht' := ht
  unfold decBody decWhirCut at ht'
  obtain ⟨config, hc, -⟩ := Option.bind_eq_some_iff.mp ht'
  have hd : nbData (bc w.1.1) (pd w.1.1) (π w.1.1) w.1.2 =
      some ⟨startOn (bc w.1.1) (pd w.1.1) (π w.1.1), u, t, config⟩ := by
    simp only [nbData, hx, Option.bind_some, ht, hc, Option.map_some]
  have hTd : nbTargets D bc pd π w.1 = fun ℓ' g ↦
      roundTarget (⟨startOn (bc w.1.1) (pd w.1.1) (π w.1.1), u, t, config⟩ : NBData) D
        (wordsOf w.1.2 u) ℓ' g := by
    funext ℓ' g
    simp only [nbTargets, hd, Option.bind_some]
  rw [hTd]
  exact hitPast_of_not_noBad D hf hpre hd hseed hrep hnb

end MldsaGkr.Security128.Outer
