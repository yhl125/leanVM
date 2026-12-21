import MldsaGkr.Extraction.SetsBase.Scheduled.Rounds
import MldsaGkr.Extraction.SetsBase.Scheduled.Seed

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open Verifier.Sets (DepthOK)
open Profiles (suffixSchedule schedule)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom OracleComp OracleSpec Finset
open scoped ENNReal

variable (p : Params) (hp : Wide p)

theorem start_factsI {ℓ₀ ℓ : Log} (hpre : ℓ₀ <+: ℓ)
    {dg : Digest} {π : Proof} {seed : KeccakState}
    (hseed : (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ) (lookF ℓ) = some seed) :
    ∃ i₀, OutAt ℓ i₀ seed ∧
      (∀ ℓ', ℓ₀ <+: ℓ' → ℓ' <+: ℓ → i₀ < ℓ'.length →
        startOnI p hp dg π ℓ' = some (startState π seed)) ∧
      ((Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ₀) (lookF ℓ₀) = some seed ∨ ℓ₀.length ≤ i₀) := by
  rcases hs₀ : (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ₀) (lookF ℓ₀) with _ | seed₀
  · obtain ⟨j₀, hj₀, hout, hk⟩ := seed_freshI p hp hpre hseed (by rw [hs₀]; rfl)
    refine ⟨j₀, hout, fun ℓ' _ h2 h3 ↦ ?_, Or.inr hj₀⟩
    rw [startOnI, List.prefix_iff_eq_take.mp h2, hk _ h3, Option.map_some]
  · have hss : seed₀ = seed := by
      obtain ⟨ℓ₁, rfl⟩ := hpre
      rw [innerSeed_run_append p hp hs₀ ℓ₁] at hseed
      exact Option.some.inj hseed
    subst hss
    have hseed' := hseed
    rw [innerSeed_run_option] at hseed'
    obtain ⟨i₀, hi, hei, -⟩ := (lookF_eq_some_iff ℓ _ seed₀).mp hseed'
    refine ⟨i₀, ⟨hi, _, hei⟩, fun ℓ' h1 _ _ ↦ ?_, Or.inl rfl⟩
    obtain ⟨ℓ₁, rfl⟩ := h1
    rw [startOnI, innerSeed_run_append p hp hs₀ ℓ₁, Option.map_some]

theorem hitPast_of_not_noBadI (D : ExactDecoder) {n : ℕ} (ok : DepthOK (variant p hp) (depth n)) {ℓ₀ ℓ : Log}
    (hf : ¬ Fail (Proof.Rom.Sets.innerSeeds p hp n (depth n)) ℓ) (hpre : ℓ₀ <+: ℓ) {dg : Digest} {π : Proof} {d : NBDataI}
    (hd : nbDataI p hp (depth n) dg π ℓ₀ = some d) {seed : KeccakState}
    (hseed : (Proof.Rom.Sets.innerSeed p hp dg).run (lookH ℓ) (lookF ℓ) = some seed)
    {tr : WhirTrace} {s' : VerifierProgramState}
    (hrep : replayU (lookF ℓ) (innerProgramCut p hp n dg) (startState π seed) = some ((true, tr), s'))
    (hnb : ¬ NoBadTrace D (Soundness.SetsRom.codes p hp (depth n)) (wordsOfI ℓ₀ d.u) (innerKnown p hp (depth n) d.u.known) tr 0) :
    HitPastG (GrindTargetHit (fun ℓ' i ↦ d.target p hp (depth n) D (wordsOfI ℓ₀ d.u) ℓ' i)) ℓ₀.length ℓ := by
  classical
  generalize Proof.Rom.Sets.innerSeeds p hp n (depth n) = σ at hf
  have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := by
    obtain ⟨ℓ₁, rfl⟩ := hpre
    exact fun x v hx ↦ lookF_append_of_some hx ℓ₁
  unfold nbDataI at hd
  obtain ⟨u, hu, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hd
  let cfg := config (suffixSchedule (variant p hp) (depth n))
  set s0 := startState π seed with hs0
  obtain ⟨u', t', hu', -, ht', hagree⟩ := extractorReplayI_cut p hp ok hpre hseed hrep
  rw [hu] at hu'
  cases hu'
  rw [ht] at ht'
  cases ht'
  obtain ⟨g, r, hkn, hget, hbad⟩ := exists_roundBad D _ _ tr t 0 _ hagree hnb
  obtain ⟨hist, hfull, hdec⟩ := replayU_innerCut_split p hp ok hrep
  obtain ⟨hlr, hrounds⟩ := decLevels_rounds (16+(depth n+1)) 0 0 cfg hdec
  obtain ⟨q, hq, hdr⟩ := hrounds g r hget
  set D' : NBDataI := ⟨startOnI p hp dg π, u, t⟩ with hD'
  have hq' : (starts p hp (depth n))[g]? = some q := hq
  obtain ⟨hopR, hopA⟩ := sk_opsI p hp hq
  set off := mOff p hp (depth n) with hoff
  have hHdrop : ∀ q', hist.drop (off + q') = (hist.drop (mOff p hp (depth n))).drop q' := fun q' ↦ by
    simp only [List.drop_drop, hoff]
  have hdr' : decRound (hist.drop (off + q)) = some r := by rw [hHdrop]; exact hdr
  unfold decRound at hdr'
  simp only [List.getElem?_drop] at hdr'
  -- The round's last read and its challenge on the true replay.
  have hfull' : skelReplay (lookF ℓ) (skInner p hp (depth n)) [] s0 = some (hist, s') := hfull
  set mA := off + q + 2 with hmA
  have hlenSK : mA < (skInner p hp (depth n)).length := (List.getElem?_eq_some_iff.mp hopA).1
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
  have hroundsEq : ∀ m, off + q ≤ m →
      (traceRounds tr).take g = NBDataI.rounds p hp (depth n) (hist.take m) g := fun m hm ↦ by
    refine List.ext_getElem? fun n' ↦ ?_
    simp only [NBDataI.rounds, List.getElem?_take, List.getElem?_map]
    split_ifs with hn'
    · have hn'R : n' < (traceRounds tr).length := by
        have := (List.getElem?_eq_some_iff.mp hget).1
        omega
      rw [List.getElem?_eq_getElem hn'R]
      obtain ⟨q', hq'', hdr''⟩ := hrounds n' _ (List.getElem?_eq_getElem hn'R)
      have hsep := roundStarts_sep _ 0 0 cfg n' g q' q hq'' hq hn'
      have hq''' : (starts p hp (depth n))[n']? = some q' := hq''
      rw [hq''', Option.map_some, decRound_take (by omega), hHdrop, hdr'']
      rfl
    · rfl
  have hbadT : RoundBad D (Soundness.SetsRom.codes p hp (depth n)) (wordsOfI ℓ₀ u) t 0 g
      (NBDataI.rounds p hp (depth n) (hist.take mA) g) (challengeOf uA) := by
    rw [← hroundsEq mA (by omega), ← roundBad_take, ← hαA]
    exact hbad
  -- Where the replay starts.
  obtain ⟨i₀, hout, hstart, hfr⟩ := start_factsI p hp (π := π) hpre hseed
  -- The round's challenge is a hit where it is drawn past `ℓ₀`.
  have hα : (ℓ₀.length ≤ i₀ ∨ ∃ xm ∈ skelIn (lookF ℓ) ((skInner p hp (depth n)).take mA) [] s0 ++
      opPreIn .sample sA ++ [tA], lookF ℓ₀ xm = none) →
      HitPastG (GrindTargetHit (fun ℓ' g ↦ D'.target p hp (depth n) D (wordsOfI ℓ₀ u) ℓ' g)) ℓ₀.length ℓ :=
    fun hfresh ↦ hitPast_of_skTarget hf hpre hfull' hout hopA hA htA huA hfresh
      (D'.badA p hp (depth n) D (wordsOfI ℓ₀ u) g) (by simp [opBits, powOk, Nat.mod_one])
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadT⟩) _ g fun ℓ' h1 h2 h3 ↦ by
        simp only [NBDataI.target, show D'.kn p hp (depth n) ≤ g from hkn, ↓reduceIte, hq', Option.bind_some]
        rw [show D'.start ℓ' = some s0 from hstart ℓ' h1 h2 h3, Option.bind_some]
  rcases hfr with hseed₀ | hfr
  swap
  · exact hα (Or.inl hfr)
  -- `ℓ₀` gives the seed: where the replay over `ℓ₀` stops.
  have hu₀ : replayUpToI p hp (lookF ℓ₀) (depth n) s0 = some u := by
    simpa only [extractorReplayI, hseed₀] using hu
  obtain ⟨k, hk, _, hk1, hk2⟩ := replayUpToI_spec p hp hF hfull
  rw [hu₀] at hk
  have hkk : u.known = k := by rw [Option.some.inj hk]
  have hknv : innerKnown p hp (depth n) u.known = levelsKnown (16+(depth n+1)) 0 0 cfg (k - off) := by
    simp only [innerKnown, cfg, hkk, hoff]
  have hkbound : k < off + q + 3 := by
    by_contra hcon
    push Not at hcon
    have := (lt_levelsKnown_iff _ 0 0 cfg (k - off) g q hq).mpr (by lia)
    rw [← hknv] at this
    have hkn' : innerKnown p hp (depth n) u.known ≤ g := hkn
    lia
  by_cases done : (skelReplayUpTo (lookF ℓ₀) (skInner p hp (depth n)) [] s0).2.1 = []
  · exfalso
    have hknown := decInner_known p hp hdec
    have hlen := (List.getElem?_eq_some_iff.mp hget).1
    rw [← hk2 done, ← hkk] at hknown
    exact (Nat.not_le_of_lt hlen) (hknown.trans hkn)
  obtain ⟨op₀, _, hop₀⟩ := List.exists_cons_of_ne_nil done
  obtain ⟨xm, hxm, hmiss⟩ := skelReplayUpTo_missing hF hfull hop₀
  obtain ⟨hopst, hdone⟩ := stuck_get hop₀
  rw [← hk1] at hopst hdone
  have hpre₂ := skelReplay_mono hF hdone
  rcases Nat.lt_or_ge k mA with hlt | hge
  · exact hα (Or.inr ⟨xm, List.mem_append_left _ (List.mem_append_left _
      (opIn_subset_skelIn_take hpre₂ hopst hlt hxm)), hmiss⟩)
  · have heq : k = mA := by omega
    rw [heq] at hpre₂ hopst
    rw [hopA] at hopst
    obtain rfl := (Option.some.inj hopst).symm
    rw [hA] at hpre₂
    obtain rfl := (Prod.mk.inj (Option.some.inj hpre₂)).2
    rw [opIn_eq_of_chalIn htA] at hxm
    rcases List.mem_append.mp hxm with h | h
    · exact hα (Or.inr ⟨xm,List.mem_append_left _ (List.mem_append_right _ h),hmiss⟩)
    · exact hα (Or.inr ⟨xm,List.mem_append_right _ h,hmiss⟩)

end MldsaGkr.Extraction.SetsBase.Scheduled
