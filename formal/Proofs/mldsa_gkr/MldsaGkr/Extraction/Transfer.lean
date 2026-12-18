import MldsaGkr.Proof.Rom.Queries
import LeanVM.Protocol.Rpm.ExtractF
import LeanVM.Protocol.Rpm.Generic
import LeanVM.Protocol.Rpm.RpmRelabel
import VCVio.EvalDist.Monad.Basic

namespace MldsaGkr.Extraction
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem advS2_advRG {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α) :
    Common.advS2 Common.keccakPadding Common.KState.zero (advRG A) =
      (fun y ↦ (y.1, y.2.2.map entryOfRpm)) <$>
        (simulateQ (Common.advImplLog2 Common.keccakPadding) (simulateQ relP A)).run
          (Common.SimState.init Common.KState.zero, []) := by
  have h := advImpl2_logRel A [] (Common.SimState.init Common.KState.zero)
  rw [List.map_nil] at h
  rw [← h, Functor.map_map, Common.advS2, advRG, StateT.run'_eq]
  congr 1
  funext x
  simp only [List.map_map]
  have e : entryOfRpm ∘ entryToRpm = id := funext entryOfRpm_toRpm
  rw [e, List.map_id]

theorem transcriptHashes_eq_of_mem_supportG {α : Type}
    (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {z : (α × PermutationTranscript) × HFS.QueryCache}
    (hz : z ∈ support ((simulateQ HFS.romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))).run ∅)) :
    lookupEvaluation (keccakEvaluationsOfTranscript z.1.2) = fun m ↦ (z.2 (.inl m)).map Digest256.ofRpm := by
  rw [advS2_advRG, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hfwd := Common.pathsOf_ideal2 Common.keccakPadding Common.KState.zero
    (simulateQ relP A) hw
  have hinv := cacheInv_run A _ (fun m d hd ↦ by simp at hd) w hw
  have hrep : w.2.1.1 = Common.replay Common.KState.zero w.2.1.2 := by
    have h1 := Common.run_simulateQ_foldRO
      (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding) (simulateQ relP A)
      (Common.SimState.init Common.KState.zero, []) (∅ : HFS.QueryCache)
    have hz' : ((w.1, w.2.1), w.2.2) ∈ support ((simulateQ HFS.romImpl
        ((simulateQ (Common.advImplLog2 (Msg := Bytes) Common.keccakPadding)
          (simulateQ relP A)).run (Common.SimState.init Common.KState.zero, []))).run ∅) := by
      rw [h1, support_map]
      exact ⟨w, hw, rfl⟩
    exact Common.simulator2_state_eq_replay _ _ _
      (Common.fst_mem_support_of_mem_support_rom hz')
  have hrev : ∀ m d, w.2.2 (.inl m) = some d →
      (m, d) ∈ Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2 := by
    intro m d hd
    rw [Common.pathsOf, ← hrep]
    exact hinv m d hd
  have eT : (w.2.1.2.map entryOfRpm).map (fun e ↦ (permQueryToRpm e.1, KState.toRpm e.2)) =
      w.2.1.2 := by
    rw [List.map_map]
    conv_rhs => rw [← List.map_id w.2.1.2]
    exact List.map_congr_left fun e _ ↦ entryToRpm_ofRpm e
  rw [hashesOf_transcriptPaths]
  funext m
  simp only [hashesOfB, transcriptPathsB, eT]
  rcases hc : w.2.2 (.inl m) with _ | d
  · have hn : (Common.pathsOf Common.keccakPadding Common.KState.zero w.2.1.2).find?
        (·.1 = m) = none := by
      refine List.find?_eq_none.mpr fun p hp hpm ↦ ?_
      have h' := hfwd p hp
      simp only [decide_eq_true_eq] at hpm
      rw [hpm, hc] at h'
      cases h'
    rw [hn]
    rfl
  · obtain ⟨p, hp⟩ : ∃ p, (Common.pathsOf Common.keccakPadding Common.KState.zero
        w.2.1.2).find? (·.1 = m) = some p :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨(m, d), hrev m d hc, by simp⟩)
    have hp1 := List.find?_some hp
    have h' := hfwd p (List.mem_of_find?_eq_some hp)
    simp only [decide_eq_true_eq] at hp1
    rw [hp1, hc, Option.some_inj] at h'
    rw [hp, h']
    rfl

theorem cacheF_fwdF0G {α : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    {z : (α × PermutationTranscript) × HFS.QueryCache}
    (hz : z ∈ support ((simulateQ HFS.romImpl
      (Common.advS2 Common.keccakPadding Common.KState.zero (advRG A))).run ∅))
    (s : KeccakState) : cmap z.2 (.inr s) = fwdF0 z.1.2 s := by
  rw [advS2_advRG, simulateQ_map, StateT.run_map, Common.run_simulateQ_foldRO, Functor.map_map,
    support_map] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hinv := f0Inv_run A _ ⟨rfl, fun x ↦ by simp [fwdF0]⟩ w hw
  change (cmap w.2.2) (.inr s) = fwdF0 (w.2.1.2.map entryOfRpm) s
  simp only [cmap, QueryCache.ofFn_apply]
  rw [hinv.2, ofRpm_toRpm, Option.map_map]
  have e : KState.ofRpm ∘ KState.toRpm = id := funext ofRpm_toRpm
  rw [e, Option.map_id]
  rfl

noncomputable def detRunT {α β : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) : ProbComp ((α × β) × PermutationTranscript) := do
  let (z, perms, transcript) ← (simulateQ loggedPermDet A).run ([], [])
  let v ← (simulateQ keccakCallsOverRandomPermutation (V z)).run' perms
  return ((z, v), transcript)

theorem rpmRunT_le_det {α β : Type} {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) α}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q)
    (V : α → OracleComp KeccakCalls β) (E : (α × β) × PermutationTranscript → Prop) :
    ∃ A : OracleComp (Common.permutationOracleSpec KeccakState) α, A.IsTotalQueryBound Q ∧
      Pr{let z ← runAdversaryThen B V}[E z] ≤ Pr{let z ← detRunT A V}[E z] := by
  exact exists_det_rpm _ E hB

def postGT {α β : Type} (V : α → OracleComp KeccakCalls β) (z : α × PermutationTranscript) :
    OracleComp HFSpec ((α × β) × PermutationTranscript) :=
  (fun v ↦ ((z.1, v), z.2)) <$> simulateQ toRHF (V z.1)

def gameGT {α β : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) : OracleComp D2Spec ((α × β) × PermutationTranscript) :=
  Common.rpmGame2 (pure ()) (fun _ ↦ advRG A) (fun _ z ↦ postGT V z)

theorem detRunT_evalDistEq {α β : Type} (A : OracleComp (Common.permutationOracleSpec KeccakState) α)
    (V : α → OracleComp KeccakCalls β) :
    detRunT A V =ᵈ Common.realGame2 Common.keccakPadding Common.KState.zero (gameGT A V) := by
  rw [realGame2_eq, gameGT, Common.rpmGame2]
  simp only [simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  simp only [postGT, simulateQ_map, StateT.run_map, Functor.map_map, RR,
    QueryImpl.simulateQ_compose]
  have hadv := (adv_relabel A [] []).symm
  simp only [projLog, logMap, List.map_nil, QueryImpl.simulateQ_compose] at hadv
  rw [detRunT, advRG]
  refine EvalDistEq.trans (EvalDistEq.bind_left hadv _) ?_
  rw [bind_map_left]
  refine EvalDistEq.bind_right _ fun p ↦ ?_
  have h := (post_relabel' (V p.1.1) p.2).symm.map fun v ↦ ((p.1.1, v), p.1.2)
  simp only [StateT.run'_eq, Functor.map_map, QueryImpl.simulateQ_compose, projLog, logMap] at h
  simp only [StateT.run'_eq, bind_pure_comp, Functor.map_map]
  exact h

theorem duplex_postGT {α β : Type} (V : α → OracleComp KeccakCalls β) (hV : ∀ a, DuplexVm (V a) [])
    (z : α × PermutationTranscript) :
    Common.Duplex Common.KState.zero Common.keccakNF (postGT V z) [] := by
  exact duplex_map _ _ [] (duplex_toRHF _ [] (hV z.1))

theorem isWeightBound_gameGT {α β : Type} {A : OracleComp (Common.permutationOracleSpec KeccakState) α}
    {V : α → OracleComp KeccakCalls β} {Q QV : ℕ} (hA : A.IsTotalQueryBound Q)
    (hV : ∀ a, Common.QueryCostAtMost (V a) hashBlocks QV) :
    Common.QueryCostAtMost (gameGT A V) gameCost (Q + QV) := by
  rw [gameGT, Common.rpmGame2, simulateQ_pure, pure_bind]
  refine (isWeightBound_advEmbed (isWeightBound_advRG_cost hA)).bind fun z ↦ ?_
  rw [postGT, simulateQ_map]
  exact Common.isWeightBound_map _ (isWeightBound_hfEmbed_toRHF (hV _))

theorem duplexP_innerSeed (d : Digest) (h : List KeccakState) :
    DuplexP ((Proof.Rom.innerSeed d).run callKeccak256 callKeccakF1600) h fun seed h' ↦ seed ∈ h' := by
  simp only [Seed.run, Proof.Rom.innerSeed, Seed.hsRun, pure_bind]
  exact (duplexP_queryF_bind _ _ _ _).mpr
    ⟨admissibleVm_seedInput _ _ _, fun _ ↦ List.mem_cons_self⟩

end MldsaGkr.Extraction
