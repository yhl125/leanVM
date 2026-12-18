/- Adapted from leanVM, Protocol/EndToEnd/Sound/AgreementExtractor.lean (MIT / Apache-2.0). -/
import MldsaGkr.Security128.Outer.Ladder
import LeanVM.Protocol.EndToEnd.Sound.AgreementExtractor

namespace MldsaGkr.Security128.Outer

open LeanVM LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier
open LeanVM.Protocol.LeanIsa LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open Polynomial

set_option maxHeartbeats 3000000

theorem descend_good {μ R : ℕ} (h : Whir.Admissible μ R) (D : ExactDecoder)
    (Bad : Column μ → Prop) (tr : WhirTrace) (cs : List (ℕ × ℕ × Word))
    (hg : traceGood (codesOf μ R) 0 (lvl0Pred μ Bad) tr cs) :
    ∃ m T, descendTrace D (codesOf μ R) cs tr 0 = some ⟨m, T⟩ ∧
      ∃ (hm : m = laneBits) (hμ : laneBits ≤ μ), ¬ Bad (tupleStack hμ (hm ▸ T)) := by
  obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible h)
  obtain ⟨T, hd, hT, -⟩ := descendTrace_of_traceGood D (codesOf μ R) cs
    (fun i h1 ↦ codesOf_deg_lt h i h1) tr 0 _ hg
  refine ⟨_, T, hd, ?_⟩
  simp only [lvl0Pred] at hT
  push Not at hT
  obtain ⟨hm, q, hq, hb⟩ := hT
  exact ⟨hm, F.hμ, by rwa [tupleStack_eq F.hμ hq]⟩

/-- **The agreement-set extractor**, over the tuple decoder `D`: from the adversary's
Keccak-256 and Keccak-f answers `H`, `F` and the proof `π`, the extractor's replay, the roots'
words through `H`, the lifted descent of the replay's trace, and the run of level 0's stack. -/
noncomputable def extractAS (D : ExactDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (π : Proof) : Option (Execution prog) :=
  (extractorReplay (bytecodeWords prog) (publicInputDigest input) π H F).bind fun u ↦
  (decBody u.sizes.1 u.sizes.2 u.body).bind fun tr ↦
  if hμ : laneBits ≤ u.sizes.1.stackLog then
    if 2 ^ (u.sizes.1.stackLog - laneBits) ≤ (codesOf u.sizes.1.stackLog u.sizes.2 0).n then
      (descendTraceL D (codesOf u.sizes.1.stackLog u.sizes.2) (rootWords H keys u)
        u.knownRounds tr 0).bind fun T ↦
      if hm : T.1 = laneBits then
        Extraction.candidateExecution prog input u.sizes.1 (tupleStack hμ (hm ▸ T.2)).values
      else none
    else none
  else none

/-- **The extraction does not depend on which covering keys it is given.** -/
theorem extractAS_keys_congr (D : ExactDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    {H : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : Extraction.MerkleProofs.KeysCover H keys) (hc' : Extraction.MerkleProofs.KeysCover H keys')
    (F : KeccakState → Option KeccakState) (π : Proof) :
    extractAS D prog input H keys F π = extractAS D prog input H keys' F π := by
  simp only [extractAS, rootWords, Extraction.committedWordC,
    Extraction.ExtractProofs.committedLeaves_keys_congr hc hc']

/-- **No lifted round is bad**: on the true replay of the cut verifier over the log `ℓ`, with the
extractor's replay over `ℓ₀`, the true trace's lifted rounds past the replay's known ones are not
bad (`NoBadTrace`), at the extractor's codes and words. -/
def NoBadOK (D : ExactDecoder) (bc : List K) (pd : Digest256) (π : Proof) (ℓ₀ ℓ : Log) : Prop :=
  ∀ u seed a tr s', extractorReplay bc pd π (lookH ℓ₀) (lookF ℓ₀) = some u →
    (leanVmSeed bc pd).run (lookH ℓ) (lookF ℓ) = some seed →
    replayU (lookF ℓ) (leanVmProgramCut bc pd) (startState π seed) = some ((true, (a, tr)), s') →
    NoBadTrace D (codesOf a.1.stackLog a.2)
      (rootWords (lookH ℓ₀) (Extraction.supportKeys (lookH ℓ₀)) u) u.knownRounds tr 0

variable {X : Type} {σs : Seeds X}

/-- **The extractor returns a valid execution**: without failure, on an accepted proof whose
extracted history is a good run, when no lifted round is bad and no hash entry past its log
answers a root the replay reads. -/
theorem extractAS_valid (D : ExactDecoder) {ℓ ℓ₀ : Log} {prog : LeanIsaProgram}
    {input : PublicInput} {π : Proof} (hf : ¬ Fail σs ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Rom.verify (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π = some true)
    (hG : stmtG openingIface prog input (extractedHistory (lookH ℓ) (lookF ℓ)
      (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) π))
    (hnb : NoBadOK D (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    (hroots : ¬ RootsAnswered (bytecodeWords prog) (publicInputDigest input) π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    ∃ t, extractAS D prog input (lookH ℓ₀) keys (lookF ℓ₀) π = some t ∧
      ValidExecution prog input t := by
  set bc := bytecodeWords prog
  set pd := publicInputDigest input
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : Extraction.MerkleProofs.AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]; exact answersInj_lookH (not_fail_take hf _)
  obtain ⟨seed, s, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨d, hxg⟩ := xrun_leanVmProgramG hx
  obtain ⟨s₁, h₁, -, hrep, hroot⟩ :=
    replayU_cut (F' := lookF ℓ) hxg ⟨rfl, fun _ h ↦ by simp at h⟩ fun _ _ ↦ rfl
  -- The extractor's replay agrees with the run's in its known rounds.
  obtain ⟨u, t, hext, hua, hur, ht, hagree⟩ := extractorReplay_cut hpre hseed hrep
  have hcomm := hroot.commits_eq
  -- The good run's data.
  obtain ⟨l, hl, hafter, -⟩ := xrun_after _ _ _ _ _ hxg
  rw [List.nil_append] at hl
  obtain ⟨hadm, hT⟩ := hG d (by rw [hl]; exact hafter)
  obtain ⟨hlay, hs, hwadm⟩ := hadm.choose_spec
  set s0 := hadm.choose
  -- At most `rootCap` roots.
  have hlen : s₁.roots.length ≤ rootCap := by
    have h2 := commits_length_le_of_costs (costLE_leanVmProgram bc pd)
      (after_extractedHistory (lookH ℓ) (lookF ℓ) hv).1
    rw [hcomm, List.length_map] at h2
    unfold rootCap
    omega
  have hRR : replayRoots bc pd π ℓ₀ = s₁.roots.map (·.1) := by
    simp only [replayRoots, hext, Option.map_some, Option.getD_some, hur]
    exact List.take_of_length_le (by rw [List.length_map]; exact hlen)
  -- The words are the history's.
  have hwords : ∀ ks, Extraction.MerkleProofs.KeysCover (lookH ℓ₀) ks →
      commits (extractedHistory (lookH ℓ) (lookF ℓ) (leanVmSeed bc pd)
        (leanVmVerifierProgram bc pd) π) = rootWords (lookH ℓ₀) ks u := by
    intro ks hks
    rw [hcomm, rootWords, hur]
    refine List.map_congr_left fun x hx ↦ ?_
    have hr : ∀ y, Sum.inl (y, x.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨x.1, by rw [hRR]; exact List.mem_map_of_mem hx, y, hy⟩
    rw [Extraction.MerkleProofs.committedWordC_eq hinj hks, hℓ₀,
      committedWord_eq hf hr x.2.1 x.2.2.1]
  rw [hwords keys hkeys] at hT
  -- The descent of the good trace.
  have hwadm' : Whir.Admissible (μs prog s0) d.1.2 := by rw [μs, ← hlay]; exact hwadm
  have hT' : traceGood (codesOf (μs prog s0) d.1.2) 0 (lvl0Pred (μs prog s0) (badOf prog input s0))
      d.2 (rootWords (lookH ℓ₀) keys u) := hT
  obtain ⟨m, T, hdesc, hm, hμ, hnb'⟩ := descend_good hwadm' D _ d.2 _ hT'
  -- The lifted descent is that descent.
  have hNB := hnb u seed d.1 d.2 _ hext hseed hrep
  rw [← hwords _ (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover hkeys)), hwords keys hkeys] at hNB
  simp only [μs] at hdesc hμ hwadm' hT'
  rw [hlay] at hNB
  have hL := descendTraceL_eq D (codesOf (verifierLayout prog s0).stackLog d.1.2) _
    (fun i h1 ↦ codesOf_deg_lt hwadm' i h1) d.2 0 u.knownRounds hNB
    (startDegs_of_traceGood _ _ d.2 0 _ hT') hdesc
  rw [← descendTraceL_congr D _ _ 0 hagree] at hL
  have hM : M3Holds (leanIsaInstance prog s0) input (toI prog s0 (tupleStack hμ (hm ▸ T))) :=
    not_not.mp hnb'
  obtain ⟨t', hct, hvt⟩ := Halting.candidateExecution_of_extracted hs hM
  refine ⟨t', ?_, hvt⟩
  rw [toI, candidateExecution_cast] at hct
  have hn : 2 ^ (μs prog s0 - laneBits) ≤ (codesOf (μs prog s0) d.1.2 0).n := by
    obtain ⟨level, rest, F⟩ := level0Facts (shapeOK_of_admissible hwadm')
    rw [LevelCode.n, F.hκ₀]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)
  simp only [μs] at hn hct
  have hext' : extractorReplay (bytecodeWords prog) (publicInputDigest input) π (lookH ℓ₀)
      (lookF ℓ₀) = some u := hext
  simp only [extractAS, hext', Option.bind_some]
  rw [hua, ht, Option.bind_some, hlay, dite_eq_left hμ, ite_eq_left hn, hL, Option.bind_some,
    dite_eq_left hm]
  exact hct

end MldsaGkr.Security128.Outer
