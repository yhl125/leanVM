import MldsaGkr.Extraction.Scheduled.LiftBound

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom
open scoped ENNReal

theorem extractIn_valid (D : NearDecoder) {n : ℕ} (tag : validCount n) {dg : Digest} {π : Proof} {ℓ ℓ₀ : Log}
    (hf : ¬ Fail (Proof.Rom.innerSeeds n (depth n)) ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ) (Proof.Rom.innerSeed dg) (MldsaGkr.program n (generated (depth n)) dg) π = some true)
    (hG : TraceGood n (generated (depth n)) dg (extractedHistory (lookH ℓ) (lookF ℓ) (Proof.Rom.innerSeed dg)
      (MldsaGkr.program n (generated (depth n)) dg) π))
    (hs₀ : ((Proof.Rom.innerSeed dg).run (lookH ℓ₀) (lookF ℓ₀)).isSome)
    (hnb : NoBadOKI D n dg π ℓ₀ ℓ)
    (hroots : ¬ RootsAnsweredI (depth n) dg π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    GoodOut n dg (extractIn D (depth n) dg (lookH ℓ₀) keys (lookF ℓ₀) π) := by
  have lo := depth_ge n
  have hi : depth n ≤ 24 := by have := tag.2; lia
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : Extraction.MerkleProofs.AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]; exact answersInj_lookH (not_fail_take hf _)
  obtain ⟨seed, _, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨tr, hxg⟩ := xrun_innerProgramG hx
  obtain ⟨s₁, _, _, hrep, hroot⟩ := replayU_innerCut (F' := lookF ℓ) hi hxg
    ⟨rfl, fun _ h ↦ by simp at h⟩ fun _ _ ↦ rfl
  obtain ⟨seed₀, hseed₀⟩ := Option.isSome_iff_exists.mp hs₀
  have hseq : seed₀ = seed := by
    obtain ⟨rest, hrest⟩ := hpre
    have := innerSeed_run_append hseed₀ rest
    rw [hrest, hseed] at this
    exact (Option.some.inj this).symm
  subst hseq
  -- The extractor's replay agrees with the run's up to its stuck point.
  have hF : ∀ x v, lookF ℓ₀ x = some v → lookF ℓ x = some v := fun x v hx ↦ by
    obtain ⟨rest, hrest⟩ := hpre
    rw [← hrest]
    exact lookF_append_of_some hx rest
  have hrep' : replayU (lookF ℓ) (innerProgramCut n dg) (startState π seed₀) =
      some ((true, tr), _) := hrep
  obtain ⟨u, t, hu, hur, ht, hagree⟩ := replayUpToI_cut (n := n) hF lo hi hs hrep'
  have hext : extractorReplayI (depth n) dg π (lookH ℓ₀) (lookF ℓ₀) = some u := by
    simpa only [extractorReplayI, hseed₀, Option.bind_some] using hu
  obtain ⟨_, hsk, _⟩ := replayU_innerCut_split lo hi hs hrep'
  have hlen : s₁.roots.length = rootCount (depth n) := by
    simpa only [startState, List.length_nil, Nat.zero_add, skInner_roots hi hs] using roots_length_skelReplay _ _ _ hsk
  have hRR : replayRootsI (depth n) dg π ℓ₀ = s₁.roots.map (·.1) := by
    simp only [replayRootsI, hext, Option.map_some, Option.getD_some, hur]
    exact List.take_of_length_le (by rw [List.length_map]; exact hlen.le)
  have hcomm := hroot.commits_eq
  have hwords : ∀ ks, Extraction.MerkleProofs.KeysCover (lookH ℓ₀) ks →
      commits (extractedHistory (lookH ℓ) (lookF ℓ) (Proof.Rom.innerSeed dg)
        (MldsaGkr.program n (generated (depth n)) dg) π) = rootWordsI (lookH ℓ₀) ks u.roots := by
    intro ks hks
    rw [hcomm, rootWordsI, hur]
    refine List.map_congr_left fun x hx ↦ ?_
    have hr : ∀ y, Sum.inl (y, x.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨x.1, by rw [hRR]; exact List.mem_map_of_mem hx, y, hy⟩
    rw [Extraction.MerkleProofs.committedWordC_eq hinj hks, hℓ₀,
      committedWord_eq hf hr x.2.1 x.2.2.1]
  obtain ⟨_, hl, ha, _⟩ := xrun_after _ _ _ _ _ hxg
  rw [List.nil_append] at hl
  have hT := hG tr (by rw [hl]; exact ha)
  change traceGood (codes (generated (depth n))) 0 (lvl0Pred _ _) tr _ at hT
  rw [hwords keys hkeys] at hT
  obtain ⟨T, hdesc, hgood, -⟩ := descendTrace_of_traceGood D (codes (generated (depth n))) _
    (fun i j h1 h2 ↦ WhirExt.codes_thr hs i j h1 h2) tr 0 _ hT
  simp only [lvl0Pred] at hgood
  push Not at hgood
  obtain ⟨hm, q, hq, hb⟩ := hgood
  have hμ : laneBits ≤ 16 + depth n := by change 6 ≤ _; lia
  have hgood := Classical.not_not.mp (show ¬ badCandidate n (generated (depth n)) dg _ q from hb)
  have eq := tupleStack_eq hμ hq
  have hNB := hnb u seed₀ tr _ hext hseed hrep
  rw [← hwords _ (Extraction.ExtractProofs.keysCover_supportKeys
    (Extraction.ExtractProofs.finite_of_keysCover hkeys)), hwords keys hkeys] at hNB
  have hL := descendTraceL_eq D (codes (generated (depth n))) _
    (fun i j h1 h2 ↦ WhirExt.codes_thr hs i j h1 h2) tr 0 (innerKnown (depth n) u.known) hNB
    (startDegs_of_traceGood _ _ (WhirExt.codes_fold_le hs) tr 0 _ hT) hdesc
  rw [← descendTraceL_congr D _ _ 0 hagree] at hL
  refine ⟨q, ?_, hgood.2⟩
  simp only [extractIn, hext, ht, Option.bind_some, dite_eq_left hμ, hL, dite_eq_left hm]
  exact congrArg some eq

end MldsaGkr.Extraction.Scheduled
