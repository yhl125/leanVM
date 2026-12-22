import InnerProver.Coins.Fuel
import MldsaGkr.Extraction.Cost
import MldsaGkr.Extraction.Transfer

namespace MldsaGkr.Prover.Coins
open MldsaGkr.Verifier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Whir.Complete LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom
open LeanVM LeanVM.RpmVcv OracleComp OracleSpec
open scoped ENNReal

theorem widths_max {α : Type} {v : VerifierProgram α} (hw : WidthsLE 64 v) :
    WidthsLE maxWidth v := by
  induction v with
  | ret | fail => trivial
  | read _ ih | sample _ ih | query _ _ _ ih => exact fun x ↦ ih x (hw x)
  | grind _ _ ih => exact ih hw
  | commit _ _ _ _ ih => exact ⟨hw.1.trans (by decide),ih hw.2⟩

theorem inner_width {n : ℕ} (tag : validCount n) (d : Digest256) :
    WidthsLE maxWidth (Verifier.program n (generated (depth n)) d) := by
  have hi : depth n ≤ 24 := by have := tag.2; omega
  have hs : Checked (depth n) (generated (depth n)) := (profile n tag.1 tag.2).property
  rw [← program_eq_verifier]
  apply widths_max
  apply Extraction.widths_of_fits (full_fits hs)
  rw [List.append_assoc]
  exact WhirExt.widthsLE (depth_ge n) hi

attribute [local irreducible] DuplexP in
theorem attempt_duplex (d : Digest256) (P : VerifierProgram Bool) (S : Strategy) (f : ℕ) :
    DuplexVm (attempt d P S f) [] := by
  rw [duplexVm_iff_duplexP]
  unfold attempt proveM
  exact (Extraction.duplexP_innerSeed d []).bind fun _ _ hs ↦
    duplexP_proveFromM _ _ _ _ _ _ _ hs

theorem no_queries (A : OracleComp KeccakCalls Unit) (h : A.IsTotalQueryBound 0) :
    A = pure () := by
  induction A using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind t k ih =>
    rw [isTotalQueryBound_query_bind_iff] at h
    exact absurd h.1 (by decide)

def readBack (d : Digest256) (P : VerifierProgram Bool) : Option Bytes → OracleComp KeccakCalls Bool
  | none => pure false
  | some π => verifierComp (Proof.Rom.innerSeed d) P π

theorem weights {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal) :
    let P := Verifier.program n (generated (depth n)) d
    let X := attempt d P S (2^24)
    Common.QueryCostAtMost X hashBlocks (2^85) ∧
      Common.QueryCostAtMost (X >>= readBack d P) hashBlocks (2^85) := by
  intro P X
  have hc := (program_bounds tag d).2
  have hw := inner_width tag d
  let σ := Proof.Rom.innerSeed d
  have hQ : IsTotalQueryBound X (1 + 2^18 * proverFactor 35 (2^24)) :=
    isTotalQueryBound_bind (isTotalQueryBound_seedRun σ) fun seed ↦
      isTotalQueryBound_proveM hc S seed (2^24)
  have hV (r) : IsTotalQueryBound (readBack d P r) (1 + 2^18 / 4) := by
    cases r with
    | none => trivial
    | some π => exact isTotalQueryBound_verifierComp hc σ π
  have hseed : AllQueriesSatisfy (σ.run callKeccak256 callKeccakF1600) Short := by
    simpa only [σ, Proof.Rom.innerSeed, Seed.run, Seed.hsRun, pure_bind] using
      allQ_queryF (seedInput Proof.Verify.iv d)
  have hX : AllQueriesSatisfy X Short :=
    allQueriesSatisfy_bind hseed fun seed ↦ allQ_proveM _ _ seed _ hw hs
  have hY (r) : AllQueriesSatisfy (readBack d P r) Short := by
    cases r with
    | none => exact allQ_pure _
    | some π => exact allQueriesSatisfy_bind hseed fun seed ↦ allQ_runProof _ seed π hw hc
  exact ⟨(isWeightBound_of_isTotalQueryBound hashBlocks (2^30) hQ
      (hX.mono fun _ h ↦ hashBlocks_le_of_short h)).mono (by decide),
    (isWeightBound_of_isTotalQueryBound hashBlocks (2^30) (isTotalQueryBound_bind hQ hV)
      ((allQueriesSatisfy_bind hX hY).mono fun _ h ↦ hashBlocks_le_of_short h)).mono (by decide)⟩

theorem rpm_fuel {n : ℕ} (tag : validCount n) (d : Digest256) (S : Strategy)
    (hs : ∀ chal, shapedI (Verifier.program n (generated (depth n)) d) S chal) :
    let P := Verifier.program n (generated (depth n)) d
    Pr{let z ← detRun (pure ()) (fun _ ↦ attempt d P S (2^24))}[z.2 = none] ≤
      ((3 + depth n / 4 : ℕ) : ℝ≥0∞) * missProb 17 ^ (2^24) + rpmError (2^160) := by
  intro P
  have hW := (weights tag d S hs).1.mono (show 2^85 ≤ (2^160 : ℕ) by decide)
  obtain ⟨A,hA,h⟩ := detRun_le_rom (pure ()) (fun _ ↦ attempt d P S (2^24))
    (fun _ ↦ attempt_duplex _ _ _ _) (Q := 0) (by trivial) (fun _ ↦ hW) (fun z ↦ z.2 = none)
  rw [no_queries A hA, simulateQ_pure, StateT.run_pure, pure_bind, romStep, prEvent_map, zero_add] at h
  exact h.trans (add_le_add (fuel_bound tag d S) le_rfl)

end MldsaGkr.Prover.Coins
