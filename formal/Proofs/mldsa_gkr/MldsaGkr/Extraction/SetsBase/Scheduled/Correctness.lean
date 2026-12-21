import MldsaGkr.Soundness.SetsRom.Rom
import MldsaGkr.Extraction.SetsBase.Scheduled.LiftBound

namespace MldsaGkr.Extraction.SetsBase.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier

open LeanVM LeanVM.Protocol.Rom
open scoped ENNReal

theorem extractIn_valid (p : Params) (hp : Wide p) (D : ExactDecoder) {n : ℕ}
    (tag : Verifier.Sets.validCount (variant p hp) n) {dg : Digest} {π : Proof} {ℓ ℓ₀ : Log}
    (hf : ¬ Fail (Proof.Rom.Sets.innerSeeds p hp n (depth n)) ℓ) (hpre : ℓ₀ <+: ℓ)
    (hv : Soundness.SetsRom.replay p hp n (dg, π) ℓ = some true)
    (hG : Soundness.SetsRom.TraceGood p hp n dg (Soundness.SetsRom.history p hp n (dg, π) ℓ))
    (hnb : NoBadOKI p hp D n dg π ℓ₀ ℓ)
    (hroots : ¬ RootsAnsweredI p hp (depth n) dg π ℓ₀ ℓ)
    {keys : List Bytes} (hkeys : Extraction.MerkleProofs.KeysCover (lookH ℓ₀) keys) :
    GoodOut p n dg (extractIn p hp D (depth n) dg (lookH ℓ₀) keys (lookF ℓ₀) π) := by
  have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
  have hℓ₀ : ℓ₀ = ℓ.take ℓ₀.length := List.prefix_iff_eq_take.mp hpre
  have hinj : Extraction.MerkleProofs.AnswersInj (lookH ℓ₀) := by
    rw [hℓ₀]; exact answersInj_lookH (not_fail_take hf _)
  delta Soundness.SetsRom.replay at hv
  delta Soundness.SetsRom.history at hG
  obtain ⟨seed, _, hseed, hx⟩ := xrun_of_verify hv
  obtain ⟨tr, hxg⟩ := xrun_innerProgramG p hp hx
  obtain ⟨s₁, _, _, hrep, hroot⟩ := replayU_innerCut p hp (F' := lookF ℓ) ok hxg
    ⟨rfl, fun _ h ↦ by simp at h⟩ fun _ _ ↦ rfl
  have hrep' : replayU (lookF ℓ) (innerProgramCut p hp n dg) (startState π seed) =
      some ((true, tr), _) := hrep
  obtain ⟨u, t, hext, hur, ht, hagree⟩ := extractorReplayI_cut p hp ok hpre hseed hrep'
  obtain ⟨_, hsk, _⟩ := replayU_innerCut_split p hp ok hrep'
  have hlen : s₁.roots.length = rootCount p hp (depth n) := by
    simpa only [startState, List.length_nil, Nat.zero_add, skInner_roots p hp ok] using roots_length_skelReplay _ _ _ hsk
  have hRR : replayRootsI p hp (depth n) dg π ℓ₀ = s₁.roots.map (·.1) := by
    simp only [replayRootsI, hext, Option.map_some, Option.getD_some, hur]
    exact List.take_of_length_le (by rw [List.length_map]; exact hlen.le)
  have hcomm := hroot.commits_eq
  have hwords : ∀ ks, Extraction.MerkleProofs.KeysCover (lookH ℓ₀) ks →
      commits (extractedHistory (lookH ℓ) (lookF ℓ) (Proof.Rom.Sets.innerSeed p hp dg)
        (Soundness.SetsRom.program p hp n dg) π) = rootWordsI (lookH ℓ₀) ks u.roots := by
    intro ks hks
    rw [hcomm, hur]
    delta rootWordsI
    refine List.map_congr_left fun x hx ↦ ?_
    have hr : ∀ y, Sum.inl (y, x.1) ∉ ℓ.drop ℓ₀.length := fun y hy ↦
      hroots ⟨x.1, by rw [hRR]; exact List.mem_map_of_mem hx, y, hy⟩
    rw [Extraction.MerkleProofs.committedWordC_eq hinj hks, hℓ₀,
      committedWord_eq hf hr x.2.1 x.2.2.1]
  obtain ⟨_, hl, ha, _⟩ := xrun_after _ _ _ _ _ hxg
  rw [List.nil_append] at hl
  have hT := (Soundness.SetsRom.trace_iff p hp tag dg _).mp hG tr (by rw [hl]; exact ha)
  rw [hwords keys hkeys] at hT
  obtain ⟨T, hdesc, hgood, -⟩ := descendTrace_of_traceGood D (Soundness.SetsRom.codes p hp (depth n)) _
    (Soundness.SetsRom.descent_threshold p hp ok) tr 0 _ hT
  delta lvl0Pred at hgood
  obtain ⟨hm,hgood⟩ := Classical.not_forall.mp hgood
  obtain ⟨q,hgood⟩ := Classical.not_forall.mp hgood
  obtain ⟨hq,hb⟩ := Classical.not_imp.mp hgood
  have hμ : laneBits ≤ 17 + depth n := le_trans (by decide : laneBits ≤ 17) (Nat.le_add_right _ _)
  rw [Soundness.SetsRom.badCandidate_iff] at hb
  have hgood := Classical.not_not.mp hb
  have eq := tupleStack_eq hμ hq
  have hNB := hnb u seed tr _ hext hseed hrep
  rw [← hwords _ (Extraction.ExtractProofs.keysCover_supportKeys
    (Extraction.ExtractProofs.finite_of_keysCover hkeys)), hwords keys hkeys] at hNB
  have hL := descendTraceL_eq D (Soundness.SetsRom.codes p hp (depth n)) _
    (Soundness.SetsRom.descent_threshold p hp ok) tr 0 (innerKnown p hp (depth n) u.known) hNB
    (startDegs_of_traceGood _ _ tr 0 _ hT) hdesc
  rw [← descendTraceL_congr D _ _ 0 hagree] at hL
  refine ⟨q, ?_, hgood.2⟩
  delta extractIn
  rw [hext, Option.bind_some, ht, Option.bind_some, dite_eq_left hμ, hL, Option.bind_some, dite_eq_left hm]
  exact congrArg some eq

end MldsaGkr.Extraction.SetsBase.Scheduled
