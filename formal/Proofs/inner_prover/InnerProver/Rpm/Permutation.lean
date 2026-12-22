import InnerProver.Coins.Transfer
import LeanVM.Protocol.ExperimentRpm

namespace MldsaGkr.Prover.RpmProof
open LeanVM LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable {α : Type}

def calls {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState) :
    QueryImpl KeccakCalls m
  | .inl x => keccak256With F x
  | .inr s => F s

-- Expand the two calls before running the statement's single permutation.
private theorem read_public (X : OracleComp KeccakCalls α) :
    Rpm.toOracleComp (simulateQ (calls Rpm.queryPermutation) X) =
      simulateQ keccakCallsOverQueryPermutation X := by
  change Rpm.toOracleComp (simulateQ keccakCallsOverRpm X) = _
  rw [toOracleComp_simulateQ, toOracleComp_keccakCallsOverRpm]

private theorem cost_one (s : KeccakState) :
    Common.QueryCostAtMost (Common.queryPermutation s) Common.permutationCallCost 1 :=
  Common.isWeightBound_query (spec := Common.RandomPermutationOracles)
    Common.permutationCallCost (.inr (.forward s))

private theorem cost_blocks (n : Nat) (s : KeccakState) (bs : List UInt8) :
    Common.QueryCostAtMost (absorbWith Common.queryPermutation n s bs)
      Common.permutationCallCost (n+1) := by
  induction n generalizing s bs with
  | zero => exact cost_one _
  | succ n ih =>
    rw [absorbWith,show n+1+1 = 1+(n+1) by omega]
    exact (cost_one _).bind fun _ => ih _ _

private theorem cost_call (t : KeccakCalls.Domain) :
    Common.QueryCostAtMost (keccakCallsOverQueryPermutation t) Common.permutationCallCost
      (hashBlocks t) := by
  cases t with
  | inr x => exact cost_one x
  | inl bs =>
    simp only [keccakCallsOverQueryPermutation, keccak256With, bind_pure_comp]
    exact Common.isWeightBound_map _ (cost_blocks _ _ _)

theorem public_cost (X : OracleComp KeccakCalls α) (q : Nat)
    (hw : Common.QueryCostAtMost X hashBlocks q) :
    (simulateQ (calls Rpm.queryPermutation) X).QueryCostAtMost Rpm.permutationCallCost q := by
  rw [Rpm.queryCostAtMost_permutationCallCost_iff, read_public]
  induction X using OracleComp.inductionOn generalizing q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at hw
    rw [simulateQ_query_bind]
    exact ((cost_call t).bind fun u => ih u _ (hw.2 u)).mono (by omega)

private theorem run_public (X : OracleComp KeccakCalls α) :
    Common.runWithRandomPermutation (Rpm.toOracleComp (simulateQ (calls Rpm.queryPermutation) X)) =
      (simulateQ keccakCallsOverRandomPermutation X).run' [] := by
  rw [read_public, Common.runWithRandomPermutation, simulateQ_lazy_keccakCallsOverQueryPermutation]

-- Coins.transfer specializes detRun_le_rom to a fixed Unit and zero outside
-- queries. Here X includes the reader and its second seed.
theorem public_transfer (X : OracleComp KeccakCalls α) (hd : DuplexVm X [])
    (hw : Common.QueryCostAtMost X hashBlocks (2^160)) (e : α → Prop) :
    ENNReal.ofReal (Rpm.Pr (Rpm.run (simulateQ (calls Rpm.queryPermutation) X)) e) ≤
      Pr{let z ← (simulateQ KeccakCalls.randomOracle X).run ∅}[e z.1] + rpmError (2^160) := by
  rw [Rpm.Pr_run, run_public]
  have h := Coins.transfer X hd hw e
  simp only [detRun,simulateQ_pure,StateT.run_pure,pure_bind,bind_pure_comp,prEvent_map] at h
  exact h

private abbrev Forward := KeccakState →ₒ KeccakState
private abbrev Edges := Common.PermutationEdges KeccakState
private def ask (s : KeccakState) : OracleComp Forward KeccakState := liftM (Forward.query s)

-- Flatten even the padded tree hashes into forward calls, so that replay
-- never has to assume a separate consistency property for digest answers.
private theorem flatten {m : Type → Type} [Monad m] [LawfulMonad m]
    (F : QueryImpl Forward m) (X : OracleComp KeccakCalls α) :
    simulateQ F (simulateQ (calls ask) X) = simulateQ (calls F) X := by
  rw [← QueryImpl.simulateQ_compose]
  refine congrArg (fun impl => simulateQ impl X) ?_
  funext t
  cases t with
  | inl bs =>
    change simulateQ F (keccak256With ask bs) = keccak256With F bs
    rw [Common.simulateQ_keccak256With]
    simp only [ask, simulateQ_spec_query]
  | inr s => exact simulateQ_spec_query F s

private def agrees (edges : Edges) (F : KeccakState → KeccakState) :=
  ∀ x y, Common.forwardLookup edges x = some y → F x = y

private theorem forward_replay (X : OracleComp Forward α) (edges : Edges) (z : α × Edges)
    (hz : z ∈ support ((simulateQ (spec := Forward) lazyPermutationForward X).run edges)) :
    ∃ F : KeccakState → KeccakState, agrees edges F ∧ simulateQ (r := Id) F X = z.1 := by
  induction X using OracleComp.inductionOn generalizing edges with
  | pure a =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    refine ⟨fun s => (Common.forwardLookup edges s).getD s,?_,rfl⟩
    intro s y hy
    simp [hy]
  | query_bind s k ih =>
    rw [simulateQ_query_bind,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨⟨y,next⟩,hy,rest⟩ := hz
    obtain ⟨F,hF,ok⟩ := ih y next rest
    have step : agrees edges F ∧ F s = y := by
      change (y,next) ∈ support ((lazyPermutationForward s).run edges) at hy
      simp only [lazyPermutationForward,Common.lazyRandomPermutation,StateT.run_mk] at hy
      cases he : Common.forwardLookup edges s with
      | some u =>
        rw [he] at hy
        simp only [support_pure,Set.mem_singleton_iff,Prod.mk.injEq] at hy
        obtain ⟨rfl,rfl⟩ := hy
        exact ⟨hF,hF s y he⟩
      | none =>
        rw [he] at hy
        simp only [support_map,Set.mem_image,Prod.mk.injEq] at hy
        obtain ⟨_,_,rfl,rfl⟩ := hy
        refine ⟨?_,hF _ _ (by simp [Common.forwardLookup])⟩
        intro x u hu
        have ne : s ≠ x := fun h => by
          subst x
          cases he.symm.trans hu
        exact hF x u (by rw [Common.forwardLookup, ite_eq_right ne]; exact hu)
    refine ⟨F,step.1,?_⟩
    rw [simulateQ_query_bind]
    change simulateQ (r := Id) F (k (F s)) = z.1
    rwa [step.2]

theorem public_replay (X : OracleComp KeccakCalls α) (a : α)
    (ha : a ∈ support (Common.runWithRandomPermutation
      (Rpm.toOracleComp (simulateQ (calls Rpm.queryPermutation) X)))) :
    ∃ F : KeccakState → KeccakState, simulateQ (calls (m := Id) F) X = a := by
  rw [run_public, StateT.run'_eq, support_map] at ha
  obtain ⟨z,hz,rfl⟩ := ha
  change z ∈ support ((simulateQ (calls lazyPermutationForward) X).run []) at hz
  rw [← flatten (m := StateT Edges ProbComp) lazyPermutationForward X] at hz
  obtain ⟨F,_,ok⟩ := forward_replay _ _ _ hz
  exact ⟨F, (flatten (m := Id) F X).symm.trans ok⟩

end MldsaGkr.Prover.RpmProof
