import MldsaGkr.Extraction.Correctness
import MldsaGkr.Extraction.SetsBase.Scheduled.Correctness
import MldsaGkr.Soundness.SetsFull.EveryN
import MldsaGkr.WhirExt.SetsFull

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

theorem inner_partI_logged2 {n : ℕ} (tag : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (Soundness.SetsRom.familyVerifier p hp n)}[
      Soundness.SetsRom.acceptAndBadAt p hp n (Soundness.SetsRom.TraceGood p hp n)
        ((w.1.1, w.2.1), w.2.2)] ≤
      let T := Q + Soundness.SetsRom.QV p hp (depth n)
      T * ((2 : ℝ≥0∞)⁻¹ ^ 128 + ((5 * T : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have full := Soundness.SetsFull.rom_full_log p hp tag A Q hA _ List.mem_cons_self
  have margin := Soundness.SetsRom.sharp_margin_every_n p hp tag
  simp only [Soundness.SetsRom.PrFullLog, MldsaGkr.PrFullLog, Soundness.SetsFull.fullLogBound,
    logExperiment_eq_logged2, prEvent_map] at full
  apply full.trans
  dsimp only
  gcongr

theorem innerExtract_logged2 (D : ExactDecoder) (n : ℕ) (tag : Verifier.Sets.validCount (variant p hp) n)
    (A : OracleComp KeccakCalls (Digest × Proof)) (Q : ℕ) (hA : IsTotalQueryBound A Q) :
    Pr{let w ← logged2 A (Soundness.SetsRom.familyVerifier p hp n)}[w.2.1 = true ∧
      ¬ SetsBase.Scheduled.GoodOut p n w.1.1.1 (SetsBase.Scheduled.extractIn p hp D (depth n)
        w.1.1.1 (lookH w.1.2) (Extraction.supportKeys (lookH w.1.2)) (lookF w.1.2) w.1.1.2)] ≤
      SetsBase.Scheduled.epsRomIn p hp n Q := by
  let V := Soundness.SetsRom.familyVerifier p hp n
  have ok := ((Verifier.Sets.count_depth _ _).mp tag).2
  have hV := Soundness.SetsRom.queryBound p hp tag
  have h₁ := inner_partI_logged2 p hp tag A Q hA
  have h₂ := SetsBase.Scheduled.prEvent_logged2_noBadOKI_le p hp A V _ hV D n ok Prod.fst Prod.snd
  have h₃ := SetsBase.Scheduled.prEvent_logged2_rootsI_le p hp A V _ hV (depth n) Prod.fst Prod.snd
  apply (prEvent_mono _ _ _ ?_).trans ((prEvent_or_le _ _ _).trans
    (add_le_add ((prEvent_or_le _ _ _).trans (add_le_add h₁ h₂)) h₃))
  rintro w ⟨accepted, bad⟩
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨⟨hfull, hprefix, noLift⟩, _, roots⟩ := hn
  have good := not_or.mp (fun h ↦ hfull ⟨accepted, h⟩)
  have hf := good.1
  have replay := not_ne_iff.mp (not_or.mp good.2).1
  have run := not_not.mp (not_or.mp good.2).2
  have nb := Classical.byContradiction fun h ↦ noLift ⟨hf,h⟩
  exact bad (SetsBase.Scheduled.extractIn_valid p hp D tag hf (not_not.mp hprefix) replay run nb roots
    (Extraction.ExtractProofs.keysCover_supportKeys
      (Extraction.ExtractProofs.finite_of_keysCover (keysCover_lookH _))))

end MldsaGkr.Extraction.SetsFull.Scheduled
