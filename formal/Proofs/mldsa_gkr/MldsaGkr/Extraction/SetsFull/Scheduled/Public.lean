import MldsaGkr.Extraction.Scheduled.Public
import MldsaGkr.Extraction.SetsFull.Scheduled.Rpm

namespace MldsaGkr.Extraction.SetsFull.Scheduled
open MLDSA.Spec (Params)
open Rows.Parametric (Wide)
open Proof.Sets (variant)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Whir.Params MldsaGkr.Verifier
open MldsaGkr.Bridge.StatementTree (Count)
open LeanVM LeanVM.Protocol.Rom LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

variable (p : Params) (hp : Wide p)

def dgOf (n : ℕ) (rows : Fin n → Bridge.Sets.Record p) : Digest := pinDigest (digestOfSet p n rows)

def PublicOut (n : ℕ) (rows : Fin n → Bridge.Sets.Record p) (o : Option (Column (17 + depth n))) : Prop :=
  ∃ q, o = some q ∧ (PublicMatchesAndVerifiesSet p n rows (Soundness.SetsRom.stackWords n q) ∨
    StatementPathCollisionSet p n rows (Soundness.SetsRom.stackWords n q))

theorem public_or_collision_of_goodOut {n : ℕ} (tag : Verifier.Sets.validCount (variant p hp) n)
    (rows : Fin n → Bridge.Sets.Record p) {o : Option (Column (17 + depth n))}
    (h : SetsBase.Scheduled.GoodOut p n (dgOf p n rows) o) : PublicOut p n rows o := by
  obtain ⟨q, ho, hg⟩ := h
  rw [dgOf, Proof.Rom.Sets.bytes_pinDigest] at hg
  exact ⟨q, ho, (relation_fips_set p hp n tag.1 ((Verifier.Sets.native_preflight _ _).mp tag).2.1 rows _ hg).2⟩

alias runAdversaryThen_map := Extraction.Scheduled.runAdversaryThen_map

theorem innerExtractRpm_public (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    {B : OracleComp (unifSpec + Common.permutationOracleSpec KeccakState) ((Fin n → Bridge.Sets.Record p) × Proof)}
    {Q : ℕ} (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← runAdversaryThen B fun a ↦
        Soundness.SetsRom.familyVerifier p hp n (dgOf p n a.1, a.2)}[
      z.1.2 = true ∧ ¬ PublicOut p n z.1.1.1
        (SetsBase.Scheduled.transcriptExtractIn p hp D (depth n) (dgOf p n z.1.1.1) z.2 z.1.1.2)] ≤
      SetsBase.Scheduled.epsRomIn p hp n Q + rpmError (Q + Soundness.SetsRom.QV p hp (depth n) * 4) := by
  let f : ((Fin n → Bridge.Sets.Record p) × Proof) → Digest × Proof := fun a ↦ (dgOf p n a.1, a.2)
  have h := innerExtractRpm p hp D n tag (B := f <$> B) (Common.isWeightBound_map f hB)
  rw [runAdversaryThen_map, prEvent_map] at h
  exact (prEvent_mono _ _ _ fun z ⟨accepted, bad⟩ ↦
    ⟨accepted, fun good ↦ bad (public_or_collision_of_goodOut p hp tag z.1.1.1 good)⟩).trans h

end MldsaGkr.Extraction.SetsFull.Scheduled
