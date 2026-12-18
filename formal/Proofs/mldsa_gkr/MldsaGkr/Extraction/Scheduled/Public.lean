import MldsaGkr.Extraction.Scheduled.Rpm

namespace MldsaGkr.Extraction.Scheduled
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal
open MldsaGkr.Bridge.StatementTree (Record)

def dgOf (n : ℕ) (rows : Fin n → Record) : Digest := pinDigest (digestOf n rows)

def PublicOut (n : ℕ) (rows : Fin n → Record) (o : Option (Column (16 + depth n))) : Prop :=
  ∃ q, o = some q ∧ (PublicMatchesAndVerifies n rows (stackWords q) ∨ StatementPathCollision n rows (stackWords q))

theorem public_or_collision_of_goodOut {n : ℕ} (tag : validCount n) (rows : Fin n → Record)
    {o : Option (Column (16 + depth n))} (h : GoodOut n (dgOf n rows) o) : PublicOut n rows o := by
  obtain ⟨q, ho, hg⟩ := h
  rw [dgOf, Proof.Rom.bytes_pinDigest] at hg
  exact ⟨q, ho, (relation_fips n tag.1 tag.2 rows _ hg).2⟩

theorem runAdversaryThen_map {α α' β : Type} (f : α → α')
    (B : OracleComp Common.RandomPermutationOracles α) (V : α' → OracleComp KeccakCalls β) :
    runAdversaryThen (f <$> B) V =
      (fun z ↦ ((f z.1.1, z.1.2), z.2)) <$> runAdversaryThen B (fun a ↦ V (f a)) := by
  simp only [runAdversaryThen, simulateQ_map, StateT.run_map, bind_map_left, map_bind,
    Functor.map_map, bind_pure_comp]

theorem innerExtractRpm_public (D : ExactDecoder) (n : ℕ) (tag : validCount n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n → Record) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        MldsaGkr.familyVerifier n (scheduleFor n) (dgOf n a.1, a.2)}[
      z.1.2 = true ∧ ¬ PublicOut n z.1.1.1
        (transcriptExtractIn D (depth n) (dgOf n z.1.1.1) z.2 z.1.1.2)] ≤
      epsRomIn n Q + rpmError (Q + QV (generated (depth n)) * 4) := by
  let f : ((Fin n → Record) × Proof) → Digest × Proof := fun a ↦ (dgOf n a.1, a.2)
  have h := innerExtractRpm D n tag (B := f <$> B) (Common.isWeightBound_map f hB)
  rw [runAdversaryThen_map, prEvent_map] at h
  exact (prEvent_mono _ _ _ fun z ⟨accepted, bad⟩ ↦
    ⟨accepted, fun good ↦ bad (public_or_collision_of_goodOut tag z.1.1.1 good)⟩).trans h

end MldsaGkr.Extraction.Scheduled
